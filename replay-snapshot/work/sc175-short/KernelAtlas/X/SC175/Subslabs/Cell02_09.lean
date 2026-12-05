import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_9.v).add v.v) T1_2 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix109 = some suffix295 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add v.v) T1_2 T2_9 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix295 = some suffix368 := by decide +kernel

private noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add T4_1.v).add v.v) T1_2 T2_9 T3_8 T4_1 v

private theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix368 = some suffix369 := by decide +kernel

private theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix369 = some suffix446 := by decide +kernel

private theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.l suffix447 = some suffix450 := by decide +kernel

private theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.l T5_2.r suffix450 = some suffix451 := by decide +kernel

private theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.l suffix451 = some suffix451 := by decide +kernel

private theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.l T4_1.r T5_2.r suffix451 = some suffix451 := by decide +kernel

private theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.l suffix451 = some suffix452 := by decide +kernel

private theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.l T5_2.r suffix452 = some suffix452 := by decide +kernel

private theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.l suffix452 = some suffix452 := by decide +kernel

private theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.l T3_8.r T4_1.r T5_2.r suffix452 = some suffix452 := by decide +kernel

private theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.l suffix452 = some suffix469 := by decide +kernel

private theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.l T5_2.r suffix469 = some suffix474 := by decide +kernel

private theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.l suffix474 = some suffix475 := by decide +kernel

private theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.l T4_1.r T5_2.r suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.l suffix476 = some suffix483 := by decide +kernel

private theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.l T5_2.r suffix483 = some suffix486 := by decide +kernel

private theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.l suffix486 = some suffix487 := by decide +kernel

private theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_9.r T3_8.r T4_1.r T5_2.r suffix487 = some suffix488 := by decide +kernel

private theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.l suffix488 = some suffix505 := by decide +kernel

private theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.l T5_2.r suffix505 = some suffix506 := by decide +kernel

private theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.l suffix506 = some suffix507 := by decide +kernel

private theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.l T4_1.r T5_2.r suffix507 = some suffix508 := by decide +kernel

private theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.l suffix508 = some suffix509 := by decide +kernel

private theorem ok_root_8_1_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.l T5_2.r suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_8_1_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.l suffix510 = some suffix511 := by decide +kernel

private theorem ok_root_8_1_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.l T3_8.r T4_1.r T5_2.r suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_8_1_2_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l suffix513 = some suffix514 := by decide +kernel

private theorem ok_root_8_1_2_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r suffix514 = some suffix515 := by decide +kernel

private theorem ok_root_8_1_2_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l suffix515 = some suffix535 := by decide +kernel

private theorem ok_root_8_1_2_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r suffix535 = some suffix543 := by decide +kernel

private theorem ok_root_8_1_2_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l suffix543 = some suffix567 := by decide +kernel

private theorem ok_root_8_1_2_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r suffix567 = some suffix586 := by decide +kernel

private theorem ok_root_8_1_2_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l suffix586 = some suffix610 := by decide +kernel

private theorem ok_root_8_1_2_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r suffix610 = some suffix631 := by decide +kernel

private theorem ok_root_8_1_2_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l suffix631 = some suffix632 := by decide +kernel

private theorem ok_root_8_1_2_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r suffix632 = some suffix661 := by decide +kernel

private theorem ok_root_8_1_2_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l suffix661 = some suffix685 := by decide +kernel

private theorem ok_root_8_1_2_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r suffix685 = some suffix707 := by decide +kernel

private theorem ok_root_8_1_2_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l suffix707 = some suffix740 := by decide +kernel

private theorem ok_root_8_1_2_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r suffix740 = some suffix773 := by decide +kernel

private theorem ok_root_8_1_2_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l suffix773 = some suffix803 := by decide +kernel

private theorem ok_root_8_1_2_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r suffix803 = some suffix835 := by decide +kernel

private theorem ok_root_8_1_2_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.l suffix835 = some suffix846 := by decide +kernel

private theorem ok_root_8_1_2_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.l T5_2.l.r suffix846 = some suffix847 := by decide +kernel

private theorem ok_root_8_1_2_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.l suffix847 = some suffix848 := by decide +kernel

private theorem ok_root_8_1_2_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.l T4_1.l.r T5_2.l.r suffix848 = some suffix849 := by decide +kernel

private theorem ok_root_8_1_2_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.l suffix849 = some suffix871 := by decide +kernel

private theorem ok_root_8_1_2_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.l T5_2.l.r suffix871 = some suffix891 := by decide +kernel

private theorem ok_root_8_1_2_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.l suffix891 = some suffix924 := by decide +kernel

private theorem ok_root_8_1_2_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.l.r T4_1.l.r T5_2.l.r suffix924 = some suffix957 := by decide +kernel

private theorem ok_root_8_1_2_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.l suffix957 = some suffix970 := by decide +kernel

private theorem ok_root_8_1_2_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.l T5_2.l.r suffix970 = some suffix990 := by decide +kernel

private theorem ok_root_8_1_2_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.l suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_8_1_2_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.l T4_1.l.r T5_2.l.r suffix991 = some suffix1024 := by decide +kernel

private theorem ok_root_8_1_2_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.l suffix1024 = some suffix1056 := by decide +kernel

private theorem ok_root_8_1_2_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.l T5_2.l.r suffix1056 = some suffix1089 := by decide +kernel

private theorem ok_root_8_1_2_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.l suffix1089 = some suffix1122 := by decide +kernel

private theorem ok_root_8_1_2_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.l.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.l.r T4_1.l.r T5_2.l.r suffix1122 = some suffix1155 := by decide +kernel

private theorem ok_root_8_1_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.l suffix512 = some suffix1155 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.l suffix513 = some suffix1155
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_1_2_b24_b0
            · exact ok_root_8_1_2_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix535)
            · exact ok_root_8_1_2_b24_b2
            · exact ok_root_8_1_2_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
            · exact ok_root_8_1_2_b24_b4
            · exact ok_root_8_1_2_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
            · exact ok_root_8_1_2_b24_b6
            · exact ok_root_8_1_2_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_8_1_2_b24_b8
            · exact ok_root_8_1_2_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
            · exact ok_root_8_1_2_b24_b10
            · exact ok_root_8_1_2_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
            · exact ok_root_8_1_2_b24_b12
            · exact ok_root_8_1_2_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
            · exact ok_root_8_1_2_b24_b14
            · exact ok_root_8_1_2_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_8_1_2_b24_b16
            · exact ok_root_8_1_2_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_8_1_2_b24_b18
            · exact ok_root_8_1_2_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_8_1_2_b24_b20
            · exact ok_root_8_1_2_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_8_1_2_b24_b22
            · exact ok_root_8_1_2_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_8_1_2_b24_b24
            · exact ok_root_8_1_2_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_1_2_b24_b26
            · exact ok_root_8_1_2_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_8_1_2_b24_b28
            · exact ok_root_8_1_2_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
            · exact ok_root_8_1_2_b24_b30
            · exact ok_root_8_1_2_b24_b31

private theorem ok_root_8_1_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.l T5_2.r suffix1155 = some suffix1269 := by decide +kernel

private theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.l suffix1269 = some suffix1415 := by decide +kernel

private theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.r suffix1415 = some suffix1451 := by decide +kernel

private theorem ok_root_8_1_2_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1452 = some suffix1458 := by decide +kernel

private theorem ok_root_8_1_2_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1458 = some suffix1459 := by decide +kernel

private theorem ok_root_8_1_2_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1459 = some suffix1460 := by decide +kernel

private theorem ok_root_8_1_2_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1460 = some suffix1461 := by decide +kernel

private theorem ok_root_8_1_2_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1461 = some suffix1462 := by decide +kernel

private theorem ok_root_8_1_2_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1462 = some suffix1463 := by decide +kernel

private theorem ok_root_8_1_2_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1463 = some suffix1464 := by decide +kernel

private theorem ok_root_8_1_2_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1464 = some suffix1465 := by decide +kernel

private theorem ok_root_8_1_2_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1465 = some suffix1485 := by decide +kernel

private theorem ok_root_8_1_2_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1485 = some suffix1516 := by decide +kernel

private theorem ok_root_8_1_2_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1516 = some suffix1538 := by decide +kernel

private theorem ok_root_8_1_2_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1538 = some suffix1571 := by decide +kernel

private theorem ok_root_8_1_2_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1571 = some suffix1572 := by decide +kernel

private theorem ok_root_8_1_2_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1572 = some suffix1580 := by decide +kernel

private theorem ok_root_8_1_2_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1580 = some suffix1581 := by decide +kernel

private theorem ok_root_8_1_2_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1581 = some suffix1582 := by decide +kernel

private theorem ok_root_8_1_2_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1582 = some suffix1595 := by decide +kernel

private theorem ok_root_8_1_2_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1595 = some suffix1609 := by decide +kernel

private theorem ok_root_8_1_2_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1609 = some suffix1638 := by decide +kernel

private theorem ok_root_8_1_2_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1638 = some suffix1668 := by decide +kernel

private theorem ok_root_8_1_2_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_8_1_2_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1669 = some suffix1670 := by decide +kernel

private theorem ok_root_8_1_2_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1670 = some suffix1677 := by decide +kernel

private theorem ok_root_8_1_2_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1677 = some suffix1678 := by decide +kernel

private theorem ok_root_8_1_2_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1678 = some suffix1707 := by decide +kernel

private theorem ok_root_8_1_2_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1707 = some suffix1740 := by decide +kernel

private theorem ok_root_8_1_2_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1740 = some suffix1773 := by decide +kernel

private theorem ok_root_8_1_2_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1773 = some suffix1806 := by decide +kernel

private theorem ok_root_8_1_2_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1806 = some suffix1813 := by decide +kernel

private theorem ok_root_8_1_2_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1813 = some suffix1837 := by decide +kernel

private theorem ok_root_8_1_2_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1837 = some suffix1862 := by decide +kernel

private theorem ok_root_8_1_2_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1862 = some suffix1895 := by decide +kernel

private theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.l suffix1451 = some suffix1895 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.l suffix1452 = some suffix1895
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_8_1_2_b28_b0
            · exact ok_root_8_1_2_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_8_1_2_b28_b2
            · exact ok_root_8_1_2_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
            · exact ok_root_8_1_2_b28_b4
            · exact ok_root_8_1_2_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1464)
            · exact ok_root_8_1_2_b28_b6
            · exact ok_root_8_1_2_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
            · exact ok_root_8_1_2_b28_b8
            · exact ok_root_8_1_2_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_8_1_2_b28_b10
            · exact ok_root_8_1_2_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_8_1_2_b28_b12
            · exact ok_root_8_1_2_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
            · exact ok_root_8_1_2_b28_b14
            · exact ok_root_8_1_2_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
            · exact ok_root_8_1_2_b28_b16
            · exact ok_root_8_1_2_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1638)
            · exact ok_root_8_1_2_b28_b18
            · exact ok_root_8_1_2_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_8_1_2_b28_b20
            · exact ok_root_8_1_2_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_8_1_2_b28_b22
            · exact ok_root_8_1_2_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
            · exact ok_root_8_1_2_b28_b24
            · exact ok_root_8_1_2_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_8_1_2_b28_b26
            · exact ok_root_8_1_2_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
            · exact ok_root_8_1_2_b28_b28
            · exact ok_root_8_1_2_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
            · exact ok_root_8_1_2_b28_b30
            · exact ok_root_8_1_2_b28_b31

private theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.r suffix1895 = some suffix2038 := by decide +kernel

private theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.l suffix2038 = some suffix2203 := by decide +kernel

private theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.r suffix2203 = some suffix2284 := by decide +kernel

private theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_2 T2_9 T3_8 T4_1 T5_2 suffix446 = some suffix2284 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_8 T4_1 T5_2 suffix447 = some suffix2284
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix488)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix483)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2203)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

private theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix2284 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix2288 = some suffix2289 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix368 = some suffix2289 := by
  have h12 : allH [] run_root_8_1 suffix2289 = some suffix2289 := rfl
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

private theorem ok_root_8_2 : run_root_8 T4_2 suffix2289 = some suffix2294 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix2294 = some suffix2294 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2294 = some suffix2294 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2294 = some suffix2294 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2294 = some suffix2296 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2296 = some suffix2298 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2298 = some suffix2298 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2298 = some suffix2301 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2301 = some suffix2328 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2328 = some suffix2348 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix295 = some suffix2348 := by
  have h12 : allH [] run_root_8 suffix2348 = some suffix2348 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_9.v).add v.v) T1_2 T2_9 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2348 = some suffix2351 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix2351 = some suffix2434 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix2434 = some suffix2436 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix2436 = some suffix2436 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2436 = some suffix2436 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix2436 = some suffix2440 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix2440 = some suffix2572 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix2572 = some suffix2717 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix2717 = some suffix2719 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix2719 = some suffix2719 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix2719 = some suffix2721 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix2721 = some suffix2723 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix2348 = some suffix2723 := by
  have h12 : allH [] run_root_9 suffix2723 = some suffix2723 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add v.v) T1_2 T2_9 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix2723 = some suffix2723 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix2723 = some suffix2723 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix2724 = some suffix2726 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix2726 = some suffix2728 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix2728 = some suffix2732 := by decide +kernel

private noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_6.v).add v.v) T1_2 T2_9 T3_10 T4_6 v

private theorem ok_root_10_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.l suffix2733 = some suffix2749 := by decide +kernel

private theorem ok_root_10_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.l T5_0.r suffix2749 = some suffix2754 := by decide +kernel

private theorem ok_root_10_6_0_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix2755 = some suffix2756 := by decide +kernel

private theorem ok_root_10_6_0_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix2756 = some suffix2757 := by decide +kernel

private theorem ok_root_10_6_0_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix2757 = some suffix2758 := by decide +kernel

private theorem ok_root_10_6_0_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix2758 = some suffix2759 := by decide +kernel

private theorem ok_root_10_6_0_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_10_6_0_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_10_6_0_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix2761 = some suffix2762 := by decide +kernel

private theorem ok_root_10_6_0_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix2762 = some suffix2763 := by decide +kernel

private theorem ok_root_10_6_0_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix2763 = some suffix2764 := by decide +kernel

private theorem ok_root_10_6_0_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix2764 = some suffix2769 := by decide +kernel

private theorem ok_root_10_6_0_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix2769 = some suffix2770 := by decide +kernel

private theorem ok_root_10_6_0_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix2770 = some suffix2771 := by decide +kernel

private theorem ok_root_10_6_0_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix2771 = some suffix2772 := by decide +kernel

private theorem ok_root_10_6_0_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix2772 = some suffix2773 := by decide +kernel

private theorem ok_root_10_6_0_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix2773 = some suffix2774 := by decide +kernel

private theorem ok_root_10_6_0_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix2774 = some suffix2775 := by decide +kernel

private theorem ok_root_10_6_0_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix2775 = some suffix2776 := by decide +kernel

private theorem ok_root_10_6_0_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix2776 = some suffix2777 := by decide +kernel

private theorem ok_root_10_6_0_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix2777 = some suffix2778 := by decide +kernel

private theorem ok_root_10_6_0_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix2778 = some suffix2811 := by decide +kernel

private theorem ok_root_10_6_0_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix2811 = some suffix2812 := by decide +kernel

private theorem ok_root_10_6_0_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix2812 = some suffix2813 := by decide +kernel

private theorem ok_root_10_6_0_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix2813 = some suffix2824 := by decide +kernel

private theorem ok_root_10_6_0_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix2824 = some suffix2849 := by decide +kernel

private theorem ok_root_10_6_0_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_10_6_0_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix2850 = some suffix2879 := by decide +kernel

private theorem ok_root_10_6_0_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix2879 = some suffix2912 := by decide +kernel

private theorem ok_root_10_6_0_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix2912 = some suffix2945 := by decide +kernel

private theorem ok_root_10_6_0_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix2945 = some suffix2946 := by decide +kernel

private theorem ok_root_10_6_0_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix2946 = some suffix2970 := by decide +kernel

private theorem ok_root_10_6_0_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix2970 = some suffix2998 := by decide +kernel

private theorem ok_root_10_6_0_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.l.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix2998 = some suffix3031 := by decide +kernel

private theorem ok_root_10_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.l suffix2754 = some suffix3031 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.l suffix2755 = some suffix3031
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2775)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_10_6_0_b2_b0
            · exact ok_root_10_6_0_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_10_6_0_b2_b2
            · exact ok_root_10_6_0_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_10_6_0_b2_b4
            · exact ok_root_10_6_0_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_10_6_0_b2_b6
            · exact ok_root_10_6_0_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_10_6_0_b2_b8
            · exact ok_root_10_6_0_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_6_0_b2_b10
            · exact ok_root_10_6_0_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
            · exact ok_root_10_6_0_b2_b12
            · exact ok_root_10_6_0_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
            · exact ok_root_10_6_0_b2_b14
            · exact ok_root_10_6_0_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_10_6_0_b2_b16
            · exact ok_root_10_6_0_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_10_6_0_b2_b18
            · exact ok_root_10_6_0_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
            · exact ok_root_10_6_0_b2_b20
            · exact ok_root_10_6_0_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2824)
            · exact ok_root_10_6_0_b2_b22
            · exact ok_root_10_6_0_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_10_6_0_b2_b24
            · exact ok_root_10_6_0_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_10_6_0_b2_b26
            · exact ok_root_10_6_0_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_10_6_0_b2_b28
            · exact ok_root_10_6_0_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_10_6_0_b2_b30
            · exact ok_root_10_6_0_b2_b31

private theorem ok_root_10_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_6.r T5_0.r suffix3031 = some suffix3176 := by decide +kernel

private theorem ok_root_10_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.l suffix3176 = some suffix3177 := by decide +kernel

private theorem ok_root_10_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.l T5_0.r suffix3177 = some suffix3178 := by decide +kernel

private theorem ok_root_10_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.l suffix3178 = some suffix3187 := by decide +kernel

private theorem ok_root_10_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_6.r T5_0.r suffix3187 = some suffix3194 := by decide +kernel

private theorem ok_root_10_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.l suffix3194 = some suffix3195 := by decide +kernel

private theorem ok_root_10_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.l T5_0.r suffix3195 = some suffix3196 := by decide +kernel

private theorem ok_root_10_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.l suffix3196 = some suffix3363 := by decide +kernel

private theorem ok_root_10_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_6.r T5_0.r suffix3363 = some suffix3409 := by decide +kernel

private theorem ok_root_10_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.l suffix3409 = some suffix3410 := by decide +kernel

private theorem ok_root_10_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.l T5_0.r suffix3410 = some suffix3410 := by decide +kernel

private theorem ok_root_10_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.l suffix3410 = some suffix3417 := by decide +kernel

private theorem ok_root_10_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_6.r T5_0.r suffix3417 = some suffix3422 := by decide +kernel

private theorem ok_root_10_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.l suffix3422 = some suffix3429 := by decide +kernel

private theorem ok_root_10_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_6.l T5_0.r suffix3429 = some suffix3430 := by decide +kernel

private theorem ok_root_10_6_0_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix3431 = some suffix3432 := by decide +kernel

private theorem ok_root_10_6_0_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix3432 = some suffix3433 := by decide +kernel

private theorem ok_root_10_6_0_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix3433 = some suffix3462 := by decide +kernel

private theorem ok_root_10_6_0_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix3462 = some suffix3495 := by decide +kernel

private theorem ok_root_10_6_0_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix3495 = some suffix3496 := by decide +kernel

private theorem ok_root_10_6_0_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix3496 = some suffix3509 := by decide +kernel

private theorem ok_root_10_6_0_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix3509 = some suffix3523 := by decide +kernel

private theorem ok_root_10_6_0_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix3523 = some suffix3555 := by decide +kernel

private theorem ok_root_10_6_0_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix3555 = some suffix3556 := by decide +kernel

private theorem ok_root_10_6_0_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix3556 = some suffix3557 := by decide +kernel

private theorem ok_root_10_6_0_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix3557 = some suffix3590 := by decide +kernel

private theorem ok_root_10_6_0_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix3590 = some suffix3623 := by decide +kernel

private theorem ok_root_10_6_0_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix3623 = some suffix3626 := by decide +kernel

private theorem ok_root_10_6_0_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix3626 = some suffix3646 := by decide +kernel

private theorem ok_root_10_6_0_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix3646 = some suffix3669 := by decide +kernel

private theorem ok_root_10_6_0_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix3669 = some suffix3702 := by decide +kernel

private theorem ok_root_10_6_0_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.l suffix3702 = some suffix3703 := by decide +kernel

private theorem ok_root_10_6_0_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.l.r suffix3703 = some suffix3704 := by decide +kernel

private theorem ok_root_10_6_0_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.l suffix3704 = some suffix3705 := by decide +kernel

private theorem ok_root_10_6_0_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.l.r suffix3705 = some suffix3706 := by decide +kernel

private theorem ok_root_10_6_0_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.l suffix3706 = some suffix3706 := by decide +kernel

private theorem ok_root_10_6_0_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.l.r suffix3706 = some suffix3707 := by decide +kernel

private theorem ok_root_10_6_0_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.l suffix3707 = some suffix3708 := by decide +kernel

private theorem ok_root_10_6_0_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.l.r suffix3708 = some suffix3724 := by decide +kernel

private theorem ok_root_10_6_0_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.l suffix3724 = some suffix3725 := by decide +kernel

private theorem ok_root_10_6_0_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.l.r suffix3725 = some suffix3726 := by decide +kernel

private theorem ok_root_10_6_0_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.l suffix3726 = some suffix3727 := by decide +kernel

private theorem ok_root_10_6_0_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.l.r suffix3727 = some suffix3728 := by decide +kernel

private theorem ok_root_10_6_0_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.l suffix3728 = some suffix3728 := by decide +kernel

private theorem ok_root_10_6_0_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.l.r suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_10_6_0_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.l suffix3729 = some suffix3733 := by decide +kernel

private theorem ok_root_10_6_0_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.l.r suffix3733 = some suffix3760 := by decide +kernel

private theorem ok_root_10_6_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_6.r T5_0.l suffix3430 = some suffix3760 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.l T3_10.l T4_6.r T5_0.l suffix3431 = some suffix3760
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_10_6_0_b18_b0
            · exact ok_root_10_6_0_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
            · exact ok_root_10_6_0_b18_b2
            · exact ok_root_10_6_0_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3496)
            · exact ok_root_10_6_0_b18_b4
            · exact ok_root_10_6_0_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_10_6_0_b18_b6
            · exact ok_root_10_6_0_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
            · exact ok_root_10_6_0_b18_b8
            · exact ok_root_10_6_0_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3590)
            · exact ok_root_10_6_0_b18_b10
            · exact ok_root_10_6_0_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_10_6_0_b18_b12
            · exact ok_root_10_6_0_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_10_6_0_b18_b14
            · exact ok_root_10_6_0_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_10_6_0_b18_b16
            · exact ok_root_10_6_0_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
            · exact ok_root_10_6_0_b18_b18
            · exact ok_root_10_6_0_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
            · exact ok_root_10_6_0_b18_b20
            · exact ok_root_10_6_0_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
            · exact ok_root_10_6_0_b18_b22
            · exact ok_root_10_6_0_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_10_6_0_b18_b24
            · exact ok_root_10_6_0_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
            · exact ok_root_10_6_0_b18_b26
            · exact ok_root_10_6_0_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_10_6_0_b18_b28
            · exact ok_root_10_6_0_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3733)
            · exact ok_root_10_6_0_b18_b30
            · exact ok_root_10_6_0_b18_b31

private theorem ok_root_10_6_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.r.l suffix3761 = some suffix3762 := by decide +kernel

private theorem ok_root_10_6_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.l T5_0.r.r suffix3762 = some suffix3763 := by decide +kernel

private theorem ok_root_10_6_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.r.l suffix3763 = some suffix3796 := by decide +kernel

private theorem ok_root_10_6_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_6.r.r T5_0.r.r suffix3796 = some suffix3797 := by decide +kernel

private theorem ok_root_10_6_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.r.l suffix3797 = some suffix3798 := by decide +kernel

private theorem ok_root_10_6_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.l T5_0.r.r suffix3798 = some suffix3799 := by decide +kernel

private theorem ok_root_10_6_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.r.l suffix3799 = some suffix3832 := by decide +kernel

private theorem ok_root_10_6_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_6.r.r T5_0.r.r suffix3832 = some suffix3833 := by decide +kernel

private theorem ok_root_10_6_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.r.l suffix3833 = some suffix3848 := by decide +kernel

private theorem ok_root_10_6_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.l T5_0.r.r suffix3848 = some suffix3849 := by decide +kernel

private theorem ok_root_10_6_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.r.l suffix3849 = some suffix3882 := by decide +kernel

private theorem ok_root_10_6_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_6.r.r T5_0.r.r suffix3882 = some suffix3897 := by decide +kernel

private theorem ok_root_10_6_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.r.l suffix3897 = some suffix3898 := by decide +kernel

private theorem ok_root_10_6_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.l T5_0.r.r suffix3898 = some suffix3899 := by decide +kernel

private theorem ok_root_10_6_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.r.l suffix3899 = some suffix3932 := by decide +kernel

private theorem ok_root_10_6_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_6.r.r T5_0.r.r suffix3932 = some suffix3961 := by decide +kernel

private theorem ok_root_10_6_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.r.l suffix3961 = some suffix3962 := by decide +kernel

private theorem ok_root_10_6_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.l T5_0.r.r suffix3962 = some suffix3962 := by decide +kernel

private theorem ok_root_10_6_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.r.l suffix3962 = some suffix3963 := by decide +kernel

private theorem ok_root_10_6_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_6.r.r T5_0.r.r suffix3963 = some suffix3964 := by decide +kernel

private theorem ok_root_10_6_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.r.l suffix3964 = some suffix3965 := by decide +kernel

private theorem ok_root_10_6_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.l T5_0.r.r suffix3965 = some suffix3966 := by decide +kernel

private theorem ok_root_10_6_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.r.l suffix3966 = some suffix3988 := by decide +kernel

private theorem ok_root_10_6_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_6.r.r T5_0.r.r suffix3988 = some suffix3989 := by decide +kernel

private theorem ok_root_10_6_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.r.l suffix3989 = some suffix3990 := by decide +kernel

private theorem ok_root_10_6_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.l T5_0.r.r suffix3990 = some suffix3991 := by decide +kernel

private theorem ok_root_10_6_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.r.l suffix3991 = some suffix3992 := by decide +kernel

private theorem ok_root_10_6_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_6.r.r T5_0.r.r suffix3992 = some suffix3993 := by decide +kernel

private theorem ok_root_10_6_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.r.l suffix3993 = some suffix3994 := by decide +kernel

private theorem ok_root_10_6_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.l T5_0.r.r suffix3994 = some suffix3995 := by decide +kernel

private theorem ok_root_10_6_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.r.l suffix3995 = some suffix4028 := by decide +kernel

private theorem ok_root_10_6_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_6.r.r T5_0.r.r suffix4028 = some suffix4057 := by decide +kernel

private theorem ok_root_10_6_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_6.r T5_0.r suffix3760 = some suffix4057 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.l T3_10.l T4_6.r T5_0.r suffix3761 = some suffix4057
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_10_6_0_b19_b0
            · exact ok_root_10_6_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3796)
            · exact ok_root_10_6_0_b19_b2
            · exact ok_root_10_6_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_10_6_0_b19_b4
            · exact ok_root_10_6_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
            · exact ok_root_10_6_0_b19_b6
            · exact ok_root_10_6_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_10_6_0_b19_b8
            · exact ok_root_10_6_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
            · exact ok_root_10_6_0_b19_b10
            · exact ok_root_10_6_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
            · exact ok_root_10_6_0_b19_b12
            · exact ok_root_10_6_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
            · exact ok_root_10_6_0_b19_b14
            · exact ok_root_10_6_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_10_6_0_b19_b16
            · exact ok_root_10_6_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
            · exact ok_root_10_6_0_b19_b18
            · exact ok_root_10_6_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
            · exact ok_root_10_6_0_b19_b20
            · exact ok_root_10_6_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3988)
            · exact ok_root_10_6_0_b19_b22
            · exact ok_root_10_6_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3990)
            · exact ok_root_10_6_0_b19_b24
            · exact ok_root_10_6_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
            · exact ok_root_10_6_0_b19_b26
            · exact ok_root_10_6_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3994)
            · exact ok_root_10_6_0_b19_b28
            · exact ok_root_10_6_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
            · exact ok_root_10_6_0_b19_b30
            · exact ok_root_10_6_0_b19_b31

private theorem ok_root_10_6_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.r T4_6.l T5_0.l suffix4057 = some suffix4058 := by decide +kernel

private theorem ok_root_10_6_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.r T4_6.l T5_0.r suffix4058 = some suffix4059 := by decide +kernel

private theorem ok_root_10_6_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.r T4_6.r T5_0.l suffix4059 = some suffix4091 := by decide +kernel

private theorem ok_root_10_6_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.r T4_6.r T5_0.r suffix4091 = some suffix4176 := by decide +kernel

private theorem ok_root_10_6_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.l T4_6.l T5_0.l suffix4176 = some suffix4177 := by decide +kernel

private theorem ok_root_10_6_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.l T4_6.l T5_0.r suffix4177 = some suffix4178 := by decide +kernel

private theorem ok_root_10_6_0_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_6.r.l T5_0.l.l suffix4179 = some suffix4180 := by decide +kernel

private theorem ok_root_10_6_0_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_6.r.l T5_0.l.r suffix4180 = some suffix4181 := by decide +kernel

private theorem ok_root_10_6_0_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_6.r.r T5_0.l.l suffix4181 = some suffix4213 := by decide +kernel

private theorem ok_root_10_6_0_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_6.r.r T5_0.l.r suffix4213 = some suffix4246 := by decide +kernel

private theorem ok_root_10_6_0_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_6.r.l T5_0.l.l suffix4246 = some suffix4247 := by decide +kernel

private theorem ok_root_10_6_0_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_6.r.l T5_0.l.r suffix4247 = some suffix4263 := by decide +kernel

private theorem ok_root_10_6_0_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_6.r.r T5_0.l.l suffix4263 = some suffix4293 := by decide +kernel

private theorem ok_root_10_6_0_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_6.r.r T5_0.l.r suffix4293 = some suffix4326 := by decide +kernel

private theorem ok_root_10_6_0_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_6.r.l T5_0.l.l suffix4326 = some suffix4327 := by decide +kernel

private theorem ok_root_10_6_0_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_6.r.l T5_0.l.r suffix4327 = some suffix4328 := by decide +kernel

private theorem ok_root_10_6_0_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_6.r.r T5_0.l.l suffix4328 = some suffix4329 := by decide +kernel

private theorem ok_root_10_6_0_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_6.r.r T5_0.l.r suffix4329 = some suffix4353 := by decide +kernel

private theorem ok_root_10_6_0_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_6.r.l T5_0.l.l suffix4353 = some suffix4354 := by decide +kernel

private theorem ok_root_10_6_0_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_6.r.l T5_0.l.r suffix4354 = some suffix4355 := by decide +kernel

private theorem ok_root_10_6_0_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_6.r.r T5_0.l.l suffix4355 = some suffix4356 := by decide +kernel

private theorem ok_root_10_6_0_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_6.r.r T5_0.l.r suffix4356 = some suffix4381 := by decide +kernel

private theorem ok_root_10_6_0_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_6.r.l T5_0.l.l suffix4381 = some suffix4382 := by decide +kernel

private theorem ok_root_10_6_0_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_6.r.l T5_0.l.r suffix4382 = some suffix4383 := by decide +kernel

private theorem ok_root_10_6_0_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_6.r.r T5_0.l.l suffix4383 = some suffix4384 := by decide +kernel

private theorem ok_root_10_6_0_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_6.r.r T5_0.l.r suffix4384 = some suffix4415 := by decide +kernel

private theorem ok_root_10_6_0_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_6.r.l T5_0.l.l suffix4415 = some suffix4415 := by decide +kernel

private theorem ok_root_10_6_0_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_6.r.l T5_0.l.r suffix4415 = some suffix4416 := by decide +kernel

private theorem ok_root_10_6_0_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_6.r.r T5_0.l.l suffix4416 = some suffix4427 := by decide +kernel

private theorem ok_root_10_6_0_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_6.r.r T5_0.l.r suffix4427 = some suffix4458 := by decide +kernel

private theorem ok_root_10_6_0_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_6.r.l T5_0.l.l suffix4458 = some suffix4458 := by decide +kernel

private theorem ok_root_10_6_0_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_6.r.l T5_0.l.r suffix4458 = some suffix4458 := by decide +kernel

private theorem ok_root_10_6_0_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_6.r.r T5_0.l.l suffix4458 = some suffix4459 := by decide +kernel

private theorem ok_root_10_6_0_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_6.r.r T5_0.l.r suffix4459 = some suffix4460 := by decide +kernel

private theorem ok_root_10_6_0_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_6.r.l T5_0.l.l suffix4460 = some suffix4460 := by decide +kernel

private theorem ok_root_10_6_0_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_6.r.l T5_0.l.r suffix4460 = some suffix4460 := by decide +kernel

private theorem ok_root_10_6_0_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_6.r.r T5_0.l.l suffix4460 = some suffix4461 := by decide +kernel

private theorem ok_root_10_6_0_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_6.r.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_6.r.r T5_0.l.r suffix4461 = some suffix4481 := by decide +kernel

private theorem ok_root_10_6_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.l T4_6.r T5_0.l suffix4178 = some suffix4481 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.l T4_6.r T5_0.l suffix4179 = some suffix4481
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_10_6_0_b26_b0
            · exact ok_root_10_6_0_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_10_6_0_b26_b2
            · exact ok_root_10_6_0_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_10_6_0_b26_b4
            · exact ok_root_10_6_0_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
            · exact ok_root_10_6_0_b26_b6
            · exact ok_root_10_6_0_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
            · exact ok_root_10_6_0_b26_b8
            · exact ok_root_10_6_0_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4329)
            · exact ok_root_10_6_0_b26_b10
            · exact ok_root_10_6_0_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
            · exact ok_root_10_6_0_b26_b12
            · exact ok_root_10_6_0_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4356)
            · exact ok_root_10_6_0_b26_b14
            · exact ok_root_10_6_0_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4382)
            · exact ok_root_10_6_0_b26_b16
            · exact ok_root_10_6_0_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4384)
            · exact ok_root_10_6_0_b26_b18
            · exact ok_root_10_6_0_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4415)
            · exact ok_root_10_6_0_b26_b20
            · exact ok_root_10_6_0_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
            · exact ok_root_10_6_0_b26_b22
            · exact ok_root_10_6_0_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
            · exact ok_root_10_6_0_b26_b24
            · exact ok_root_10_6_0_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_10_6_0_b26_b26
            · exact ok_root_10_6_0_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
            · exact ok_root_10_6_0_b26_b28
            · exact ok_root_10_6_0_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_10_6_0_b26_b30
            · exact ok_root_10_6_0_b26_b31

private theorem ok_root_10_6_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.l T4_6.r T5_0.r suffix4481 = some suffix4727 := by decide +kernel

private theorem ok_root_10_6_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.r T4_6.l T5_0.l suffix4727 = some suffix4727 := by decide +kernel

private theorem ok_root_10_6_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.r T4_6.l T5_0.r suffix4727 = some suffix4728 := by decide +kernel

private theorem ok_root_10_6_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.r T4_6.r T5_0.l suffix4728 = some suffix4783 := by decide +kernel

private theorem ok_root_10_6_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.r T4_6.r T5_0.r suffix4783 = some suffix4896 := by decide +kernel

private theorem ok_root_10_6_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_6.v).add T5_0.v) T1_2 T2_9 T3_10 T4_6 T5_0 suffix2732 = some suffix4896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_10 T4_6 T5_0 suffix2733 = some suffix4896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3422)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
            · exact ok_root_10_6_0_b0
            · exact ok_root_10_6_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_10_6_0_b2
            · exact ok_root_10_6_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
            · exact ok_root_10_6_0_b4
            · exact ok_root_10_6_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
            · exact ok_root_10_6_0_b6
            · exact ok_root_10_6_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
            · exact ok_root_10_6_0_b8
            · exact ok_root_10_6_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
            · exact ok_root_10_6_0_b10
            · exact ok_root_10_6_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
            · exact ok_root_10_6_0_b12
            · exact ok_root_10_6_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
            · exact ok_root_10_6_0_b14
            · exact ok_root_10_6_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_10_6_0_b16
            · exact ok_root_10_6_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
            · exact ok_root_10_6_0_b18
            · exact ok_root_10_6_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
            · exact ok_root_10_6_0_b20
            · exact ok_root_10_6_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_10_6_0_b22
            · exact ok_root_10_6_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
            · exact ok_root_10_6_0_b24
            · exact ok_root_10_6_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
            · exact ok_root_10_6_0_b26
            · exact ok_root_10_6_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
            · exact ok_root_10_6_0_b28
            · exact ok_root_10_6_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4783)
            · exact ok_root_10_6_0_b30
            · exact ok_root_10_6_0_b31

private theorem ok_root_10_6_1 : run_root_10_6 T5_1 suffix4896 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_2 : run_root_10_6 T5_2 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_3 : run_root_10_6 T5_3 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_4 : run_root_10_6 T5_4 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_5 : run_root_10_6 T5_5 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_6 : run_root_10_6 T5_6 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_7 : run_root_10_6 T5_7 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_8 : run_root_10_6 T5_8 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_9 : run_root_10_6 T5_9 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_10 : run_root_10_6 T5_10 suffix4923 = some suffix4923 := by decide +kernel

private theorem ok_root_10_6_11 : run_root_10_6 T5_11 suffix4923 = some suffix4979 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix2732 = some suffix4979 := by
  have h12 : allH [] run_root_10_6 suffix4979 = some suffix4979 := rfl
  have h11 := prepend (f := run_root_10_6) ok_root_10_6_11 h12
  have h10 := prepend (f := run_root_10_6) ok_root_10_6_10 h11
  have h9 := prepend (f := run_root_10_6) ok_root_10_6_9 h10
  have h8 := prepend (f := run_root_10_6) ok_root_10_6_8 h9
  have h7 := prepend (f := run_root_10_6) ok_root_10_6_7 h8
  have h6 := prepend (f := run_root_10_6) ok_root_10_6_6 h7
  have h5 := prepend (f := run_root_10_6) ok_root_10_6_5 h6
  have h4 := prepend (f := run_root_10_6) ok_root_10_6_4 h5
  have h3 := prepend (f := run_root_10_6) ok_root_10_6_3 h4
  have h2 := prepend (f := run_root_10_6) ok_root_10_6_2 h3
  have h1 := prepend (f := run_root_10_6) ok_root_10_6_1 h2
  have h0 := prepend (f := run_root_10_6) ok_root_10_6_0 h1
  exact h0

private noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_7.v).add v.v) T1_2 T2_9 T3_10 T4_7 v

private theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_0.l suffix4980 = some suffix5081 := by decide +kernel

private theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_0.r suffix5081 = some suffix5183 := by decide +kernel

private theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_0.l suffix5183 = some suffix5184 := by decide +kernel

private theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_0.r suffix5184 = some suffix5185 := by decide +kernel

private theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_0.l suffix5185 = some suffix5190 := by decide +kernel

private theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_0.r suffix5190 = some suffix5200 := by decide +kernel

private theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_0.l suffix5200 = some suffix5200 := by decide +kernel

private theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_0.r suffix5200 = some suffix5201 := by decide +kernel

private theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_0.l suffix5201 = some suffix5310 := by decide +kernel

private theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_0.r suffix5310 = some suffix5389 := by decide +kernel

private theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_0.l suffix5389 = some suffix5390 := by decide +kernel

private theorem ok_root_10_7_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_0.r suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_10_7_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_0.l suffix5391 = some suffix5400 := by decide +kernel

private theorem ok_root_10_7_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_0.r suffix5400 = some suffix5410 := by decide +kernel

private theorem ok_root_10_7_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_0.l suffix5410 = some suffix5411 := by decide +kernel

private theorem ok_root_10_7_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_0.r suffix5411 = some suffix5412 := by decide +kernel

private theorem ok_root_10_7_0_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.l.l suffix5413 = some suffix5414 := by decide +kernel

private theorem ok_root_10_7_0_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.l.r suffix5414 = some suffix5447 := by decide +kernel

private theorem ok_root_10_7_0_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.l.l suffix5447 = some suffix5448 := by decide +kernel

private theorem ok_root_10_7_0_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.l.r suffix5448 = some suffix5449 := by decide +kernel

private theorem ok_root_10_7_0_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.l.l suffix5449 = some suffix5461 := by decide +kernel

private theorem ok_root_10_7_0_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.l.r suffix5461 = some suffix5491 := by decide +kernel

private theorem ok_root_10_7_0_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.l.l suffix5491 = some suffix5492 := by decide +kernel

private theorem ok_root_10_7_0_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.l.r suffix5492 = some suffix5503 := by decide +kernel

private theorem ok_root_10_7_0_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.l.l suffix5503 = some suffix5536 := by decide +kernel

private theorem ok_root_10_7_0_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.l.r suffix5536 = some suffix5569 := by decide +kernel

private theorem ok_root_10_7_0_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.l.l suffix5569 = some suffix5570 := by decide +kernel

private theorem ok_root_10_7_0_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.l.r suffix5570 = some suffix5603 := by decide +kernel

private theorem ok_root_10_7_0_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.l.l suffix5603 = some suffix5634 := by decide +kernel

private theorem ok_root_10_7_0_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.l.r suffix5634 = some suffix5667 := by decide +kernel

private theorem ok_root_10_7_0_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.l.l suffix5667 = some suffix5683 := by decide +kernel

private theorem ok_root_10_7_0_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.l.r suffix5683 = some suffix5713 := by decide +kernel

private theorem ok_root_10_7_0_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.l.l suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_10_7_0_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.l.r suffix5714 = some suffix5743 := by decide +kernel

private theorem ok_root_10_7_0_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.l.l suffix5743 = some suffix5744 := by decide +kernel

private theorem ok_root_10_7_0_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.l.r suffix5744 = some suffix5745 := by decide +kernel

private theorem ok_root_10_7_0_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.l.l suffix5745 = some suffix5748 := by decide +kernel

private theorem ok_root_10_7_0_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.l.r suffix5748 = some suffix5774 := by decide +kernel

private theorem ok_root_10_7_0_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.l.l suffix5774 = some suffix5775 := by decide +kernel

private theorem ok_root_10_7_0_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.l.r suffix5775 = some suffix5793 := by decide +kernel

private theorem ok_root_10_7_0_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.l.l suffix5793 = some suffix5822 := by decide +kernel

private theorem ok_root_10_7_0_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.l.r suffix5822 = some suffix5855 := by decide +kernel

private theorem ok_root_10_7_0_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.l.l suffix5855 = some suffix5878 := by decide +kernel

private theorem ok_root_10_7_0_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.l.r suffix5878 = some suffix5911 := by decide +kernel

private theorem ok_root_10_7_0_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.l.l suffix5911 = some suffix5932 := by decide +kernel

private theorem ok_root_10_7_0_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.l.r suffix5932 = some suffix5965 := by decide +kernel

private theorem ok_root_10_7_0_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.l.l suffix5965 = some suffix5984 := by decide +kernel

private theorem ok_root_10_7_0_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.l.r suffix5984 = some suffix6017 := by decide +kernel

private theorem ok_root_10_7_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_0.l suffix5412 = some suffix6017 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.l T3_10.l T4_7.l T5_0.l suffix5413 = some suffix6017
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_10_7_0_b16_b0
            · exact ok_root_10_7_0_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5448)
            · exact ok_root_10_7_0_b16_b2
            · exact ok_root_10_7_0_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5461)
            · exact ok_root_10_7_0_b16_b4
            · exact ok_root_10_7_0_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5492)
            · exact ok_root_10_7_0_b16_b6
            · exact ok_root_10_7_0_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
            · exact ok_root_10_7_0_b16_b8
            · exact ok_root_10_7_0_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_10_7_0_b16_b10
            · exact ok_root_10_7_0_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5634)
            · exact ok_root_10_7_0_b16_b12
            · exact ok_root_10_7_0_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5683)
            · exact ok_root_10_7_0_b16_b14
            · exact ok_root_10_7_0_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5793)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
            · exact ok_root_10_7_0_b16_b16
            · exact ok_root_10_7_0_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5744)
            · exact ok_root_10_7_0_b16_b18
            · exact ok_root_10_7_0_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5748)
            · exact ok_root_10_7_0_b16_b20
            · exact ok_root_10_7_0_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5775)
            · exact ok_root_10_7_0_b16_b22
            · exact ok_root_10_7_0_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5822)
            · exact ok_root_10_7_0_b16_b24
            · exact ok_root_10_7_0_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
            · exact ok_root_10_7_0_b16_b26
            · exact ok_root_10_7_0_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
            · exact ok_root_10_7_0_b16_b28
            · exact ok_root_10_7_0_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5984)
            · exact ok_root_10_7_0_b16_b30
            · exact ok_root_10_7_0_b16_b31

private theorem ok_root_10_7_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix6018 = some suffix6051 := by decide +kernel

private theorem ok_root_10_7_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix6051 = some suffix6052 := by decide +kernel

private theorem ok_root_10_7_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix6052 = some suffix6053 := by decide +kernel

private theorem ok_root_10_7_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix6053 = some suffix6054 := by decide +kernel

private theorem ok_root_10_7_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix6054 = some suffix6087 := by decide +kernel

private theorem ok_root_10_7_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix6087 = some suffix6088 := by decide +kernel

private theorem ok_root_10_7_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix6088 = some suffix6114 := by decide +kernel

private theorem ok_root_10_7_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix6114 = some suffix6115 := by decide +kernel

private theorem ok_root_10_7_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix6115 = some suffix6148 := by decide +kernel

private theorem ok_root_10_7_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix6148 = some suffix6176 := by decide +kernel

private theorem ok_root_10_7_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix6176 = some suffix6209 := by decide +kernel

private theorem ok_root_10_7_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix6209 = some suffix6233 := by decide +kernel

private theorem ok_root_10_7_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix6233 = some suffix6266 := by decide +kernel

private theorem ok_root_10_7_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix6266 = some suffix6299 := by decide +kernel

private theorem ok_root_10_7_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix6299 = some suffix6332 := by decide +kernel

private theorem ok_root_10_7_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix6332 = some suffix6365 := by decide +kernel

private theorem ok_root_10_7_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix6365 = some suffix6397 := by decide +kernel

private theorem ok_root_10_7_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix6397 = some suffix6398 := by decide +kernel

private theorem ok_root_10_7_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix6398 = some suffix6399 := by decide +kernel

private theorem ok_root_10_7_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix6399 = some suffix6400 := by decide +kernel

private theorem ok_root_10_7_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix6400 = some suffix6433 := by decide +kernel

private theorem ok_root_10_7_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix6433 = some suffix6463 := by decide +kernel

private theorem ok_root_10_7_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix6463 = some suffix6495 := by decide +kernel

private theorem ok_root_10_7_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix6495 = some suffix6528 := by decide +kernel

private theorem ok_root_10_7_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix6528 = some suffix6561 := by decide +kernel

private theorem ok_root_10_7_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix6561 = some suffix6593 := by decide +kernel

private theorem ok_root_10_7_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix6593 = some suffix6626 := by decide +kernel

private theorem ok_root_10_7_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix6626 = some suffix6659 := by decide +kernel

private theorem ok_root_10_7_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix6659 = some suffix6692 := by decide +kernel

private theorem ok_root_10_7_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix6692 = some suffix6725 := by decide +kernel

private theorem ok_root_10_7_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix6725 = some suffix6758 := by decide +kernel

private theorem ok_root_10_7_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix6758 = some suffix6791 := by decide +kernel

private theorem ok_root_10_7_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_0.r suffix6017 = some suffix6791 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.l T3_10.l T4_7.l T5_0.r suffix6018 = some suffix6791
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6054)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
            · exact ok_root_10_7_0_b17_b0
            · exact ok_root_10_7_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6053)
            · exact ok_root_10_7_0_b17_b2
            · exact ok_root_10_7_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6087)
            · exact ok_root_10_7_0_b17_b4
            · exact ok_root_10_7_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_10_7_0_b17_b6
            · exact ok_root_10_7_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6148)
            · exact ok_root_10_7_0_b17_b8
            · exact ok_root_10_7_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_10_7_0_b17_b10
            · exact ok_root_10_7_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
            · exact ok_root_10_7_0_b17_b12
            · exact ok_root_10_7_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
            · exact ok_root_10_7_0_b17_b14
            · exact ok_root_10_7_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6528)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
            · exact ok_root_10_7_0_b17_b16
            · exact ok_root_10_7_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
            · exact ok_root_10_7_0_b17_b18
            · exact ok_root_10_7_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6433)
            · exact ok_root_10_7_0_b17_b20
            · exact ok_root_10_7_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
            · exact ok_root_10_7_0_b17_b22
            · exact ok_root_10_7_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
            · exact ok_root_10_7_0_b17_b24
            · exact ok_root_10_7_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
            · exact ok_root_10_7_0_b17_b26
            · exact ok_root_10_7_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_10_7_0_b17_b28
            · exact ok_root_10_7_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_10_7_0_b17_b30
            · exact ok_root_10_7_0_b17_b31

private theorem ok_root_10_7_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_0.l suffix6791 = some suffix6838 := by decide +kernel

private theorem ok_root_10_7_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_0.r suffix6838 = some suffix6958 := by decide +kernel

private theorem ok_root_10_7_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_0.l suffix6958 = some suffix7084 := by decide +kernel

private theorem ok_root_10_7_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.r.l T4_7.l.l T5_0.r.l suffix7085 = some suffix7086 := by decide +kernel

private theorem ok_root_10_7_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.r.l T4_7.l.l T5_0.r.r suffix7086 = some suffix7087 := by decide +kernel

private theorem ok_root_10_7_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.r.l T4_7.l.r T5_0.r.l suffix7087 = some suffix7088 := by decide +kernel

private theorem ok_root_10_7_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.r.l T4_7.l.r T5_0.r.r suffix7088 = some suffix7089 := by decide +kernel

private theorem ok_root_10_7_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.r.r T4_7.l.l T5_0.r.l suffix7089 = some suffix7090 := by decide +kernel

private theorem ok_root_10_7_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.r.r T4_7.l.l T5_0.r.r suffix7090 = some suffix7091 := by decide +kernel

private theorem ok_root_10_7_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.l T3_10.r.r T4_7.l.r T5_0.r.l suffix7091 = some suffix7091 := by decide +kernel

private theorem ok_root_10_7_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.l T3_10.r.r T4_7.l.r T5_0.r.r suffix7091 = some suffix7092 := by decide +kernel

private theorem ok_root_10_7_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.r.l T4_7.l.l T5_0.r.l suffix7092 = some suffix7125 := by decide +kernel

private theorem ok_root_10_7_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.r.l T4_7.l.l T5_0.r.r suffix7125 = some suffix7157 := by decide +kernel

private theorem ok_root_10_7_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.r.l T4_7.l.r T5_0.r.l suffix7157 = some suffix7187 := by decide +kernel

private theorem ok_root_10_7_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.r.l T4_7.l.r T5_0.r.r suffix7187 = some suffix7218 := by decide +kernel

private theorem ok_root_10_7_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.r.r T4_7.l.l T5_0.r.l suffix7218 = some suffix7219 := by decide +kernel

private theorem ok_root_10_7_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.r.r T4_7.l.l T5_0.r.r suffix7219 = some suffix7220 := by decide +kernel

private theorem ok_root_10_7_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.l.r T3_10.r.r T4_7.l.r T5_0.r.l suffix7220 = some suffix7221 := by decide +kernel

private theorem ok_root_10_7_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.l.r T3_10.r.r T4_7.l.r T5_0.r.r suffix7221 = some suffix7222 := by decide +kernel

private theorem ok_root_10_7_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.r.l T4_7.l.l T5_0.r.l suffix7222 = some suffix7244 := by decide +kernel

private theorem ok_root_10_7_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.r.l T4_7.l.l T5_0.r.r suffix7244 = some suffix7245 := by decide +kernel

private theorem ok_root_10_7_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.r.l T4_7.l.r T5_0.r.l suffix7245 = some suffix7263 := by decide +kernel

private theorem ok_root_10_7_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.r.l T4_7.l.r T5_0.r.r suffix7263 = some suffix7264 := by decide +kernel

private theorem ok_root_10_7_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.r.r T4_7.l.l T5_0.r.l suffix7264 = some suffix7265 := by decide +kernel

private theorem ok_root_10_7_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.r.r T4_7.l.l T5_0.r.r suffix7265 = some suffix7266 := by decide +kernel

private theorem ok_root_10_7_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.l T3_10.r.r T4_7.l.r T5_0.r.l suffix7266 = some suffix7267 := by decide +kernel

private theorem ok_root_10_7_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.l T3_10.r.r T4_7.l.r T5_0.r.r suffix7267 = some suffix7268 := by decide +kernel

private theorem ok_root_10_7_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.r.l T4_7.l.l T5_0.r.l suffix7268 = some suffix7301 := by decide +kernel

private theorem ok_root_10_7_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.r.l T4_7.l.l T5_0.r.r suffix7301 = some suffix7334 := by decide +kernel

private theorem ok_root_10_7_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.r.l T4_7.l.r T5_0.r.l suffix7334 = some suffix7367 := by decide +kernel

private theorem ok_root_10_7_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.r.l T4_7.l.r T5_0.r.r suffix7367 = some suffix7400 := by decide +kernel

private theorem ok_root_10_7_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.r.r T4_7.l.l T5_0.r.l suffix7400 = some suffix7401 := by decide +kernel

private theorem ok_root_10_7_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.r.r T4_7.l.l T5_0.r.r suffix7401 = some suffix7402 := by decide +kernel

private theorem ok_root_10_7_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.l.r T3_10.r.r T4_7.l.r T5_0.r.l suffix7402 = some suffix7403 := by decide +kernel

private theorem ok_root_10_7_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.l.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.l.r T3_10.r.r T4_7.l.r T5_0.r.r suffix7403 = some suffix7404 := by decide +kernel

private theorem ok_root_10_7_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_0.r suffix7084 = some suffix7404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.l T3_10.r T4_7.l T5_0.r suffix7085 = some suffix7404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7086)
            · exact ok_root_10_7_0_b21_b0
            · exact ok_root_10_7_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7088)
            · exact ok_root_10_7_0_b21_b2
            · exact ok_root_10_7_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7090)
            · exact ok_root_10_7_0_b21_b4
            · exact ok_root_10_7_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7091)
            · exact ok_root_10_7_0_b21_b6
            · exact ok_root_10_7_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
            · exact ok_root_10_7_0_b21_b8
            · exact ok_root_10_7_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7187)
            · exact ok_root_10_7_0_b21_b10
            · exact ok_root_10_7_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7219)
            · exact ok_root_10_7_0_b21_b12
            · exact ok_root_10_7_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
            · exact ok_root_10_7_0_b21_b14
            · exact ok_root_10_7_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7244)
            · exact ok_root_10_7_0_b21_b16
            · exact ok_root_10_7_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_10_7_0_b21_b18
            · exact ok_root_10_7_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_10_7_0_b21_b20
            · exact ok_root_10_7_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7267)
            · exact ok_root_10_7_0_b21_b22
            · exact ok_root_10_7_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7301)
            · exact ok_root_10_7_0_b21_b24
            · exact ok_root_10_7_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_10_7_0_b21_b26
            · exact ok_root_10_7_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
            · exact ok_root_10_7_0_b21_b28
            · exact ok_root_10_7_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
            · exact ok_root_10_7_0_b21_b30
            · exact ok_root_10_7_0_b21_b31

private theorem ok_root_10_7_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_0.l suffix7404 = some suffix7417 := by decide +kernel

private theorem ok_root_10_7_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_0.r suffix7417 = some suffix7492 := by decide +kernel

private theorem ok_root_10_7_0_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix7493 = some suffix7526 := by decide +kernel

private theorem ok_root_10_7_0_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix7526 = some suffix7559 := by decide +kernel

private theorem ok_root_10_7_0_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_10_7_0_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix7560 = some suffix7593 := by decide +kernel

private theorem ok_root_10_7_0_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix7593 = some suffix7626 := by decide +kernel

private theorem ok_root_10_7_0_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix7626 = some suffix7659 := by decide +kernel

private theorem ok_root_10_7_0_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix7659 = some suffix7689 := by decide +kernel

private theorem ok_root_10_7_0_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix7689 = some suffix7722 := by decide +kernel

private theorem ok_root_10_7_0_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix7722 = some suffix7748 := by decide +kernel

private theorem ok_root_10_7_0_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix7748 = some suffix7781 := by decide +kernel

private theorem ok_root_10_7_0_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix7781 = some suffix7782 := by decide +kernel

private theorem ok_root_10_7_0_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix7782 = some suffix7815 := by decide +kernel

private theorem ok_root_10_7_0_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix7815 = some suffix7848 := by decide +kernel

private theorem ok_root_10_7_0_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix7848 = some suffix7881 := by decide +kernel

private theorem ok_root_10_7_0_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix7881 = some suffix7911 := by decide +kernel

private theorem ok_root_10_7_0_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix7911 = some suffix7944 := by decide +kernel

private theorem ok_root_10_7_0_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix7944 = some suffix7976 := by decide +kernel

private theorem ok_root_10_7_0_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix7976 = some suffix8009 := by decide +kernel

private theorem ok_root_10_7_0_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix8009 = some suffix8042 := by decide +kernel

private theorem ok_root_10_7_0_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix8042 = some suffix8075 := by decide +kernel

private theorem ok_root_10_7_0_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix8075 = some suffix8106 := by decide +kernel

private theorem ok_root_10_7_0_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix8106 = some suffix8139 := by decide +kernel

private theorem ok_root_10_7_0_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix8139 = some suffix8171 := by decide +kernel

private theorem ok_root_10_7_0_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix8171 = some suffix8204 := by decide +kernel

private theorem ok_root_10_7_0_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix8204 = some suffix8205 := by decide +kernel

private theorem ok_root_10_7_0_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix8205 = some suffix8237 := by decide +kernel

private theorem ok_root_10_7_0_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix8237 = some suffix8238 := by decide +kernel

private theorem ok_root_10_7_0_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix8238 = some suffix8271 := by decide +kernel

private theorem ok_root_10_7_0_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix8271 = some suffix8298 := by decide +kernel

private theorem ok_root_10_7_0_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix8298 = some suffix8331 := by decide +kernel

private theorem ok_root_10_7_0_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix8331 = some suffix8364 := by decide +kernel

private theorem ok_root_10_7_0_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix8364 = some suffix8397 := by decide +kernel

private theorem ok_root_10_7_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_0.l suffix7492 = some suffix8397 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.l T4_7.l T5_0.l suffix7493 = some suffix8397
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7526)
            · exact ok_root_10_7_0_b24_b0
            · exact ok_root_10_7_0_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
            · exact ok_root_10_7_0_b24_b2
            · exact ok_root_10_7_0_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_10_7_0_b24_b4
            · exact ok_root_10_7_0_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7689)
            · exact ok_root_10_7_0_b24_b6
            · exact ok_root_10_7_0_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
            · exact ok_root_10_7_0_b24_b8
            · exact ok_root_10_7_0_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
            · exact ok_root_10_7_0_b24_b10
            · exact ok_root_10_7_0_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7848)
            · exact ok_root_10_7_0_b24_b12
            · exact ok_root_10_7_0_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_10_7_0_b24_b14
            · exact ok_root_10_7_0_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_10_7_0_b24_b16
            · exact ok_root_10_7_0_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8042)
            · exact ok_root_10_7_0_b24_b18
            · exact ok_root_10_7_0_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_10_7_0_b24_b20
            · exact ok_root_10_7_0_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
            · exact ok_root_10_7_0_b24_b22
            · exact ok_root_10_7_0_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8205)
            · exact ok_root_10_7_0_b24_b24
            · exact ok_root_10_7_0_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
            · exact ok_root_10_7_0_b24_b26
            · exact ok_root_10_7_0_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8298)
            · exact ok_root_10_7_0_b24_b28
            · exact ok_root_10_7_0_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8364)
            · exact ok_root_10_7_0_b24_b30
            · exact ok_root_10_7_0_b24_b31

private theorem ok_root_10_7_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix8398 = some suffix8431 := by decide +kernel

private theorem ok_root_10_7_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix8431 = some suffix8451 := by decide +kernel

private theorem ok_root_10_7_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix8451 = some suffix8484 := by decide +kernel

private theorem ok_root_10_7_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix8484 = some suffix8508 := by decide +kernel

private theorem ok_root_10_7_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix8508 = some suffix8541 := by decide +kernel

private theorem ok_root_10_7_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix8541 = some suffix8574 := by decide +kernel

private theorem ok_root_10_7_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix8574 = some suffix8607 := by decide +kernel

private theorem ok_root_10_7_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix8607 = some suffix8640 := by decide +kernel

private theorem ok_root_10_7_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix8640 = some suffix8669 := by decide +kernel

private theorem ok_root_10_7_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix8669 = some suffix8679 := by decide +kernel

private theorem ok_root_10_7_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix8679 = some suffix8708 := by decide +kernel

private theorem ok_root_10_7_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix8708 = some suffix8709 := by decide +kernel

private theorem ok_root_10_7_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix8709 = some suffix8742 := by decide +kernel

private theorem ok_root_10_7_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix8742 = some suffix8766 := by decide +kernel

private theorem ok_root_10_7_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix8766 = some suffix8799 := by decide +kernel

private theorem ok_root_10_7_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix8799 = some suffix8827 := by decide +kernel

private theorem ok_root_10_7_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.l suffix8827 = some suffix8860 := by decide +kernel

private theorem ok_root_10_7_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.r.r suffix8860 = some suffix8893 := by decide +kernel

private theorem ok_root_10_7_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.l suffix8893 = some suffix8926 := by decide +kernel

private theorem ok_root_10_7_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.r.r suffix8926 = some suffix8959 := by decide +kernel

private theorem ok_root_10_7_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.l suffix8959 = some suffix8992 := by decide +kernel

private theorem ok_root_10_7_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.r.r suffix8992 = some suffix9025 := by decide +kernel

private theorem ok_root_10_7_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.l suffix9025 = some suffix9058 := by decide +kernel

private theorem ok_root_10_7_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.r.r suffix9058 = some suffix9091 := by decide +kernel

private theorem ok_root_10_7_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.l suffix9091 = some suffix9124 := by decide +kernel

private theorem ok_root_10_7_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.r.r suffix9124 = some suffix9147 := by decide +kernel

private theorem ok_root_10_7_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.l suffix9147 = some suffix9180 := by decide +kernel

private theorem ok_root_10_7_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.r.r suffix9180 = some suffix9211 := by decide +kernel

private theorem ok_root_10_7_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.l suffix9211 = some suffix9244 := by decide +kernel

private theorem ok_root_10_7_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.r.r suffix9244 = some suffix9277 := by decide +kernel

private theorem ok_root_10_7_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.l suffix9277 = some suffix9310 := by decide +kernel

private theorem ok_root_10_7_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.r.r suffix9310 = some suffix9343 := by decide +kernel

private theorem ok_root_10_7_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_0.r suffix8397 = some suffix9343 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.l T4_7.l T5_0.r suffix8398 = some suffix9343
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8431)
            · exact ok_root_10_7_0_b25_b0
            · exact ok_root_10_7_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8484)
            · exact ok_root_10_7_0_b25_b2
            · exact ok_root_10_7_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
            · exact ok_root_10_7_0_b25_b4
            · exact ok_root_10_7_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
            · exact ok_root_10_7_0_b25_b6
            · exact ok_root_10_7_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8669)
            · exact ok_root_10_7_0_b25_b8
            · exact ok_root_10_7_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8708)
            · exact ok_root_10_7_0_b25_b10
            · exact ok_root_10_7_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8742)
            · exact ok_root_10_7_0_b25_b12
            · exact ok_root_10_7_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8799)
            · exact ok_root_10_7_0_b25_b14
            · exact ok_root_10_7_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8860)
            · exact ok_root_10_7_0_b25_b16
            · exact ok_root_10_7_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_10_7_0_b25_b18
            · exact ok_root_10_7_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8992)
            · exact ok_root_10_7_0_b25_b20
            · exact ok_root_10_7_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_10_7_0_b25_b22
            · exact ok_root_10_7_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9124)
            · exact ok_root_10_7_0_b25_b24
            · exact ok_root_10_7_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
            · exact ok_root_10_7_0_b25_b26
            · exact ok_root_10_7_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9244)
            · exact ok_root_10_7_0_b25_b28
            · exact ok_root_10_7_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9310)
            · exact ok_root_10_7_0_b25_b30
            · exact ok_root_10_7_0_b25_b31

private theorem ok_root_10_7_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_0.l suffix9343 = some suffix9529 := by decide +kernel

private theorem ok_root_10_7_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.l suffix9530 = some suffix9531 := by decide +kernel

private theorem ok_root_10_7_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.r suffix9531 = some suffix9532 := by decide +kernel

private theorem ok_root_10_7_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.l suffix9532 = some suffix9532 := by decide +kernel

private theorem ok_root_10_7_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.r suffix9532 = some suffix9532 := by decide +kernel

private theorem ok_root_10_7_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.l suffix9532 = some suffix9533 := by decide +kernel

private theorem ok_root_10_7_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.r suffix9533 = some suffix9534 := by decide +kernel

private theorem ok_root_10_7_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.l suffix9534 = some suffix9535 := by decide +kernel

private theorem ok_root_10_7_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.r suffix9535 = some suffix9536 := by decide +kernel

private theorem ok_root_10_7_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.l suffix9536 = some suffix9537 := by decide +kernel

private theorem ok_root_10_7_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.r suffix9537 = some suffix9538 := by decide +kernel

private theorem ok_root_10_7_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.l suffix9538 = some suffix9538 := by decide +kernel

private theorem ok_root_10_7_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.r suffix9538 = some suffix9538 := by decide +kernel

private theorem ok_root_10_7_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.l suffix9538 = some suffix9539 := by decide +kernel

private theorem ok_root_10_7_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.r suffix9539 = some suffix9540 := by decide +kernel

private theorem ok_root_10_7_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.l suffix9540 = some suffix9541 := by decide +kernel

private theorem ok_root_10_7_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.r suffix9541 = some suffix9542 := by decide +kernel

private theorem ok_root_10_7_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.l suffix9542 = some suffix9575 := by decide +kernel

private theorem ok_root_10_7_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.r.l T5_0.r.r suffix9575 = some suffix9606 := by decide +kernel

private theorem ok_root_10_7_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.l suffix9606 = some suffix9607 := by decide +kernel

private theorem ok_root_10_7_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.l T4_7.r.r T5_0.r.r suffix9607 = some suffix9608 := by decide +kernel

private theorem ok_root_10_7_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.l suffix9608 = some suffix9641 := by decide +kernel

private theorem ok_root_10_7_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.r.l T5_0.r.r suffix9641 = some suffix9674 := by decide +kernel

private theorem ok_root_10_7_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.l suffix9674 = some suffix9675 := by decide +kernel

private theorem ok_root_10_7_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.l.r T4_7.r.r T5_0.r.r suffix9675 = some suffix9676 := by decide +kernel

private theorem ok_root_10_7_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.l suffix9676 = some suffix9709 := by decide +kernel

private theorem ok_root_10_7_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.r.l T5_0.r.r suffix9709 = some suffix9734 := by decide +kernel

private theorem ok_root_10_7_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.l suffix9734 = some suffix9735 := by decide +kernel

private theorem ok_root_10_7_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.l T4_7.r.r T5_0.r.r suffix9735 = some suffix9736 := by decide +kernel

private theorem ok_root_10_7_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.l suffix9736 = some suffix9769 := by decide +kernel

private theorem ok_root_10_7_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.r.l T5_0.r.r suffix9769 = some suffix9802 := by decide +kernel

private theorem ok_root_10_7_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.l suffix9802 = some suffix9803 := by decide +kernel

private theorem ok_root_10_7_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.l.r T4_7.r.r T5_0.r.r suffix9803 = some suffix9804 := by decide +kernel

private theorem ok_root_10_7_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_0.r suffix9529 = some suffix9804 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.l T4_7.r T5_0.r suffix9530 = some suffix9804
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9536)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_10_7_0_b27_b0
            · exact ok_root_10_7_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
            · exact ok_root_10_7_0_b27_b2
            · exact ok_root_10_7_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9533)
            · exact ok_root_10_7_0_b27_b4
            · exact ok_root_10_7_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_10_7_0_b27_b6
            · exact ok_root_10_7_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9537)
            · exact ok_root_10_7_0_b27_b8
            · exact ok_root_10_7_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9538)
            · exact ok_root_10_7_0_b27_b10
            · exact ok_root_10_7_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9539)
            · exact ok_root_10_7_0_b27_b12
            · exact ok_root_10_7_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9541)
            · exact ok_root_10_7_0_b27_b14
            · exact ok_root_10_7_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9575)
            · exact ok_root_10_7_0_b27_b16
            · exact ok_root_10_7_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
            · exact ok_root_10_7_0_b27_b18
            · exact ok_root_10_7_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9641)
            · exact ok_root_10_7_0_b27_b20
            · exact ok_root_10_7_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
            · exact ok_root_10_7_0_b27_b22
            · exact ok_root_10_7_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
            · exact ok_root_10_7_0_b27_b24
            · exact ok_root_10_7_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9735)
            · exact ok_root_10_7_0_b27_b26
            · exact ok_root_10_7_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9769)
            · exact ok_root_10_7_0_b27_b28
            · exact ok_root_10_7_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9803)
            · exact ok_root_10_7_0_b27_b30
            · exact ok_root_10_7_0_b27_b31

private theorem ok_root_10_7_0_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.l.l suffix9805 = some suffix9820 := by decide +kernel

private theorem ok_root_10_7_0_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.l.r suffix9820 = some suffix9853 := by decide +kernel

private theorem ok_root_10_7_0_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.l.l suffix9853 = some suffix9854 := by decide +kernel

private theorem ok_root_10_7_0_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.l.r suffix9854 = some suffix9885 := by decide +kernel

private theorem ok_root_10_7_0_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.l.l suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_10_7_0_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.l.r suffix9885 = some suffix9886 := by decide +kernel

private theorem ok_root_10_7_0_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.l.l suffix9886 = some suffix9886 := by decide +kernel

private theorem ok_root_10_7_0_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.l.r suffix9886 = some suffix9887 := by decide +kernel

private theorem ok_root_10_7_0_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.l.l suffix9887 = some suffix9888 := by decide +kernel

private theorem ok_root_10_7_0_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.l.r suffix9888 = some suffix9920 := by decide +kernel

private theorem ok_root_10_7_0_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.l.l suffix9920 = some suffix9921 := by decide +kernel

private theorem ok_root_10_7_0_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.l.r suffix9921 = some suffix9952 := by decide +kernel

private theorem ok_root_10_7_0_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.l.l suffix9952 = some suffix9952 := by decide +kernel

private theorem ok_root_10_7_0_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.l.r suffix9952 = some suffix9953 := by decide +kernel

private theorem ok_root_10_7_0_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.l.l suffix9953 = some suffix9953 := by decide +kernel

private theorem ok_root_10_7_0_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.l.r suffix9953 = some suffix9954 := by decide +kernel

private theorem ok_root_10_7_0_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.l.l suffix9954 = some suffix9963 := by decide +kernel

private theorem ok_root_10_7_0_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.l.r suffix9963 = some suffix9994 := by decide +kernel

private theorem ok_root_10_7_0_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.l.l suffix9994 = some suffix10007 := by decide +kernel

private theorem ok_root_10_7_0_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.l.r suffix10007 = some suffix10040 := by decide +kernel

private theorem ok_root_10_7_0_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.l.l suffix10040 = some suffix10040 := by decide +kernel

private theorem ok_root_10_7_0_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.l.r suffix10040 = some suffix10041 := by decide +kernel

private theorem ok_root_10_7_0_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.l.l suffix10041 = some suffix10041 := by decide +kernel

private theorem ok_root_10_7_0_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.l.r suffix10041 = some suffix10042 := by decide +kernel

private theorem ok_root_10_7_0_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.l.l suffix10042 = some suffix10052 := by decide +kernel

private theorem ok_root_10_7_0_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.l.r suffix10052 = some suffix10084 := by decide +kernel

private theorem ok_root_10_7_0_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.l.l suffix10084 = some suffix10085 := by decide +kernel

private theorem ok_root_10_7_0_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.l.r suffix10085 = some suffix10118 := by decide +kernel

private theorem ok_root_10_7_0_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.l.l suffix10118 = some suffix10118 := by decide +kernel

private theorem ok_root_10_7_0_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.l.r suffix10118 = some suffix10119 := by decide +kernel

private theorem ok_root_10_7_0_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.l.l suffix10119 = some suffix10120 := by decide +kernel

private theorem ok_root_10_7_0_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.l.r suffix10120 = some suffix10121 := by decide +kernel

private theorem ok_root_10_7_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_0.l suffix9804 = some suffix10121 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.r T4_7.l T5_0.l suffix9805 = some suffix10121
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9820)
            · exact ok_root_10_7_0_b28_b0
            · exact ok_root_10_7_0_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
            · exact ok_root_10_7_0_b28_b2
            · exact ok_root_10_7_0_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9885)
            · exact ok_root_10_7_0_b28_b4
            · exact ok_root_10_7_0_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9886)
            · exact ok_root_10_7_0_b28_b6
            · exact ok_root_10_7_0_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9888)
            · exact ok_root_10_7_0_b28_b8
            · exact ok_root_10_7_0_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
            · exact ok_root_10_7_0_b28_b10
            · exact ok_root_10_7_0_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
            · exact ok_root_10_7_0_b28_b12
            · exact ok_root_10_7_0_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9953)
            · exact ok_root_10_7_0_b28_b14
            · exact ok_root_10_7_0_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
            · exact ok_root_10_7_0_b28_b16
            · exact ok_root_10_7_0_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10007)
            · exact ok_root_10_7_0_b28_b18
            · exact ok_root_10_7_0_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10040)
            · exact ok_root_10_7_0_b28_b20
            · exact ok_root_10_7_0_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10041)
            · exact ok_root_10_7_0_b28_b22
            · exact ok_root_10_7_0_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10052)
            · exact ok_root_10_7_0_b28_b24
            · exact ok_root_10_7_0_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10085)
            · exact ok_root_10_7_0_b28_b26
            · exact ok_root_10_7_0_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10118)
            · exact ok_root_10_7_0_b28_b28
            · exact ok_root_10_7_0_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10120)
            · exact ok_root_10_7_0_b28_b30
            · exact ok_root_10_7_0_b28_b31

private theorem ok_root_10_7_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.l suffix10122 = some suffix10155 := by decide +kernel

private theorem ok_root_10_7_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.r suffix10155 = some suffix10187 := by decide +kernel

private theorem ok_root_10_7_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.l suffix10187 = some suffix10220 := by decide +kernel

private theorem ok_root_10_7_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.r suffix10220 = some suffix10253 := by decide +kernel

private theorem ok_root_10_7_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.l suffix10253 = some suffix10254 := by decide +kernel

private theorem ok_root_10_7_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.r suffix10254 = some suffix10255 := by decide +kernel

private theorem ok_root_10_7_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.l suffix10255 = some suffix10256 := by decide +kernel

private theorem ok_root_10_7_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.r suffix10256 = some suffix10257 := by decide +kernel

private theorem ok_root_10_7_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.l suffix10257 = some suffix10286 := by decide +kernel

private theorem ok_root_10_7_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.r suffix10286 = some suffix10302 := by decide +kernel

private theorem ok_root_10_7_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.l suffix10302 = some suffix10335 := by decide +kernel

private theorem ok_root_10_7_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.r suffix10335 = some suffix10363 := by decide +kernel

private theorem ok_root_10_7_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.l suffix10363 = some suffix10364 := by decide +kernel

private theorem ok_root_10_7_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.r suffix10364 = some suffix10365 := by decide +kernel

private theorem ok_root_10_7_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.l suffix10365 = some suffix10366 := by decide +kernel

private theorem ok_root_10_7_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.r suffix10366 = some suffix10367 := by decide +kernel

private theorem ok_root_10_7_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.l suffix10367 = some suffix10400 := by decide +kernel

private theorem ok_root_10_7_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.l T5_0.r.r suffix10400 = some suffix10433 := by decide +kernel

private theorem ok_root_10_7_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.l suffix10433 = some suffix10466 := by decide +kernel

private theorem ok_root_10_7_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.r.l T4_7.l.r T5_0.r.r suffix10466 = some suffix10499 := by decide +kernel

private theorem ok_root_10_7_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.l suffix10499 = some suffix10500 := by decide +kernel

private theorem ok_root_10_7_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.l T5_0.r.r suffix10500 = some suffix10501 := by decide +kernel

private theorem ok_root_10_7_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.l suffix10501 = some suffix10502 := by decide +kernel

private theorem ok_root_10_7_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.l T3_10.r.r T4_7.l.r T5_0.r.r suffix10502 = some suffix10503 := by decide +kernel

private theorem ok_root_10_7_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.l suffix10503 = some suffix10536 := by decide +kernel

private theorem ok_root_10_7_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.l T5_0.r.r suffix10536 = some suffix10566 := by decide +kernel

private theorem ok_root_10_7_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.l suffix10566 = some suffix10599 := by decide +kernel

private theorem ok_root_10_7_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.r.l T4_7.l.r T5_0.r.r suffix10599 = some suffix10632 := by decide +kernel

private theorem ok_root_10_7_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.l suffix10632 = some suffix10633 := by decide +kernel

private theorem ok_root_10_7_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.l T5_0.r.r suffix10633 = some suffix10634 := by decide +kernel

private theorem ok_root_10_7_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.l suffix10634 = some suffix10635 := by decide +kernel

private theorem ok_root_10_7_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_10.r.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_9.r.r T3_10.r.r T4_7.l.r T5_0.r.r suffix10635 = some suffix10636 := by decide +kernel

private theorem ok_root_10_7_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_0.r suffix10121 = some suffix10636 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_10.r T4_7.l T5_0.r suffix10122 = some suffix10636
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10367)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10155)
            · exact ok_root_10_7_0_b29_b0
            · exact ok_root_10_7_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10220)
            · exact ok_root_10_7_0_b29_b2
            · exact ok_root_10_7_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10254)
            · exact ok_root_10_7_0_b29_b4
            · exact ok_root_10_7_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10256)
            · exact ok_root_10_7_0_b29_b6
            · exact ok_root_10_7_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10286)
            · exact ok_root_10_7_0_b29_b8
            · exact ok_root_10_7_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10335)
            · exact ok_root_10_7_0_b29_b10
            · exact ok_root_10_7_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10364)
            · exact ok_root_10_7_0_b29_b12
            · exact ok_root_10_7_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10366)
            · exact ok_root_10_7_0_b29_b14
            · exact ok_root_10_7_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10503)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10400)
            · exact ok_root_10_7_0_b29_b16
            · exact ok_root_10_7_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10466)
            · exact ok_root_10_7_0_b29_b18
            · exact ok_root_10_7_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10500)
            · exact ok_root_10_7_0_b29_b20
            · exact ok_root_10_7_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10502)
            · exact ok_root_10_7_0_b29_b22
            · exact ok_root_10_7_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10536)
            · exact ok_root_10_7_0_b29_b24
            · exact ok_root_10_7_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10599)
            · exact ok_root_10_7_0_b29_b26
            · exact ok_root_10_7_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
            · exact ok_root_10_7_0_b29_b28
            · exact ok_root_10_7_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
            · exact ok_root_10_7_0_b29_b30
            · exact ok_root_10_7_0_b29_b31

private theorem ok_root_10_7_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_0.l suffix10636 = some suffix10708 := by decide +kernel

private theorem ok_root_10_7_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_0.r suffix10708 = some suffix10865 := by decide +kernel

private theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_2 T2_9 T3_10 T4_7 T5_0 suffix4979 = some suffix10865 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_10 T4_7 T5_0 suffix4980 = some suffix10865
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5201)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6017)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7417)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8397)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9529)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10121)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10708)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

private theorem ok_root_10_7_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.l suffix10866 = some suffix10868 := by decide +kernel

private theorem ok_root_10_7_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.l T5_1.r suffix10868 = some suffix10868 := by decide +kernel

private theorem ok_root_10_7_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.l suffix10868 = some suffix10869 := by decide +kernel

private theorem ok_root_10_7_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.l T4_7.r T5_1.r suffix10869 = some suffix10869 := by decide +kernel

private theorem ok_root_10_7_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.l suffix10869 = some suffix10870 := by decide +kernel

private theorem ok_root_10_7_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.l T5_1.r suffix10870 = some suffix10870 := by decide +kernel

private theorem ok_root_10_7_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.l suffix10870 = some suffix10871 := by decide +kernel

private theorem ok_root_10_7_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.l T3_10.r T4_7.r T5_1.r suffix10871 = some suffix10871 := by decide +kernel

private theorem ok_root_10_7_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.l suffix10871 = some suffix10872 := by decide +kernel

private theorem ok_root_10_7_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.l T5_1.r suffix10872 = some suffix10872 := by decide +kernel

private theorem ok_root_10_7_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.l suffix10872 = some suffix10872 := by decide +kernel

private theorem ok_root_10_7_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.l T4_7.r T5_1.r suffix10872 = some suffix10872 := by decide +kernel

private theorem ok_root_10_7_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.l suffix10872 = some suffix10873 := by decide +kernel

private theorem ok_root_10_7_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.l T5_1.r suffix10873 = some suffix10873 := by decide +kernel

private theorem ok_root_10_7_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.l suffix10873 = some suffix10873 := by decide +kernel

private theorem ok_root_10_7_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.l T2_9.r T3_10.r T4_7.r T5_1.r suffix10873 = some suffix10873 := by decide +kernel

private theorem ok_root_10_7_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.l suffix10873 = some suffix10965 := by decide +kernel

private theorem ok_root_10_7_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.l T5_1.r suffix10965 = some suffix10966 := by decide +kernel

private theorem ok_root_10_7_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.l suffix10966 = some suffix11003 := by decide +kernel

private theorem ok_root_10_7_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.l T4_7.r T5_1.r suffix11003 = some suffix11004 := by decide +kernel

private theorem ok_root_10_7_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.l suffix11004 = some suffix11083 := by decide +kernel

private theorem ok_root_10_7_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.l T5_1.r suffix11083 = some suffix11084 := by decide +kernel

private theorem ok_root_10_7_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.l suffix11084 = some suffix11127 := by decide +kernel

private theorem ok_root_10_7_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.l T3_10.r T4_7.r T5_1.r suffix11127 = some suffix11128 := by decide +kernel

private theorem ok_root_10_7_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.l suffix11128 = some suffix11302 := by decide +kernel

private theorem ok_root_10_7_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.l T5_1.r suffix11302 = some suffix11303 := by decide +kernel

private theorem ok_root_10_7_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.l suffix11303 = some suffix11374 := by decide +kernel

private theorem ok_root_10_7_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.l T4_7.r T5_1.r suffix11374 = some suffix11375 := by decide +kernel

private theorem ok_root_10_7_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.l suffix11375 = some suffix11535 := by decide +kernel

private theorem ok_root_10_7_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.l T5_1.r suffix11535 = some suffix11536 := by decide +kernel

private theorem ok_root_10_7_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.l suffix11536 = some suffix11621 := by decide +kernel

private theorem ok_root_10_7_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_2.r T2_9.r T3_10.r T4_7.r T5_1.r suffix11621 = some suffix11622 := by decide +kernel

private theorem ok_root_10_7_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_10.v).add T4_7.v).add T5_1.v) T1_2 T2_9 T3_10 T4_7 T5_1 suffix10865 = some suffix11622 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_10 T4_7 T5_1 suffix10866 = some suffix11622
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
            · exact ok_root_10_7_1_b0
            · exact ok_root_10_7_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10869)
            · exact ok_root_10_7_1_b2
            · exact ok_root_10_7_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10870)
            · exact ok_root_10_7_1_b4
            · exact ok_root_10_7_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10871)
            · exact ok_root_10_7_1_b6
            · exact ok_root_10_7_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_10_7_1_b8
            · exact ok_root_10_7_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10872)
            · exact ok_root_10_7_1_b10
            · exact ok_root_10_7_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
            · exact ok_root_10_7_1_b12
            · exact ok_root_10_7_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10873)
            · exact ok_root_10_7_1_b14
            · exact ok_root_10_7_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10965)
            · exact ok_root_10_7_1_b16
            · exact ok_root_10_7_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11003)
            · exact ok_root_10_7_1_b18
            · exact ok_root_10_7_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_10_7_1_b20
            · exact ok_root_10_7_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11127)
            · exact ok_root_10_7_1_b22
            · exact ok_root_10_7_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11302)
            · exact ok_root_10_7_1_b24
            · exact ok_root_10_7_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11374)
            · exact ok_root_10_7_1_b26
            · exact ok_root_10_7_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11535)
            · exact ok_root_10_7_1_b28
            · exact ok_root_10_7_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11621)
            · exact ok_root_10_7_1_b30
            · exact ok_root_10_7_1_b31

private theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix11622 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix11623 = some suffix11623 := by decide +kernel

private theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix11623 = some suffix11624 := by decide +kernel

private theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix11624 = some suffix11673 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix4979 = some suffix11673 := by
  have h12 : allH [] run_root_10_7 suffix11673 = some suffix11673 := rfl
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

private theorem ok_root_10_8 : run_root_10 T4_8 suffix11673 = some suffix11685 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix11685 = some suffix11688 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix11688 = some suffix11691 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix11691 = some suffix11691 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix2723 = some suffix11691 := by
  have h12 : allH [] run_root_10 suffix11691 = some suffix11691 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix11691 = some suffix11722 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_9.v) T1_2 T2_9 L3 L4 L5 suffix0 = some suffix11722 := by
  have h12 : allH [] run_root suffix11722 = some suffix11722 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_9 L3 L4 L5 hs_2_9 = true := by
  rw [Replay02_09.original]
  exact Replay02_09.checked
#print axioms sub2_2_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
