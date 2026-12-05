import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_8.v).add v.v) T1_8 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix109 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix109 = some suffix138 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix138 = some suffix185 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix185 = some suffix346 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix346 = some suffix370 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix370 = some suffix375 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix375 = some suffix386 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add v.v) T1_8 T2_8 T3_8 v L5

private noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_8 T3_8 T4_0 v

private theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix386 = some suffix386 := by decide +kernel

private theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix386 = some suffix508 := by decide +kernel

private theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.l suffix509 = some suffix509 := by decide +kernel

private theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.l T5_5.r suffix509 = some suffix509 := by decide +kernel

private theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.l suffix509 = some suffix509 := by decide +kernel

private theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.l T4_0.r T5_5.r suffix509 = some suffix509 := by decide +kernel

private theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.l suffix509 = some suffix515 := by decide +kernel

private theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.l T5_5.r suffix515 = some suffix516 := by decide +kernel

private theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.l suffix516 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_8.r T4_0.r T5_5.r suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.l suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.l T5_5.r suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.l suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.l T4_0.r T5_5.r suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.l suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.l T5_5.r suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.l suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_8.r T4_0.r T5_5.r suffix517 = some suffix517 := by decide +kernel

private theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.l suffix517 = some suffix521 := by decide +kernel

private theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.l T5_5.r suffix521 = some suffix522 := by decide +kernel

private theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.l suffix522 = some suffix522 := by decide +kernel

private theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.l T4_0.r T5_5.r suffix522 = some suffix522 := by decide +kernel

private theorem ok_root_8_0_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix523 = some suffix524 := by decide +kernel

private theorem ok_root_8_0_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix524 = some suffix525 := by decide +kernel

private theorem ok_root_8_0_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix525 = some suffix526 := by decide +kernel

private theorem ok_root_8_0_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix526 = some suffix527 := by decide +kernel

private theorem ok_root_8_0_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix527 = some suffix560 := by decide +kernel

private theorem ok_root_8_0_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix560 = some suffix583 := by decide +kernel

private theorem ok_root_8_0_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix583 = some suffix584 := by decide +kernel

private theorem ok_root_8_0_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix584 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix604 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix604 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix604 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix604 = some suffix604 := by decide +kernel

private theorem ok_root_8_0_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_8_0_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix605 = some suffix606 := by decide +kernel

private theorem ok_root_8_0_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix606 = some suffix607 := by decide +kernel

private theorem ok_root_8_0_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix607 = some suffix608 := by decide +kernel

private theorem ok_root_8_0_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix608 = some suffix639 := by decide +kernel

private theorem ok_root_8_0_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_8_0_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix640 = some suffix641 := by decide +kernel

private theorem ok_root_8_0_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix641 = some suffix642 := by decide +kernel

private theorem ok_root_8_0_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix642 = some suffix675 := by decide +kernel

private theorem ok_root_8_0_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix675 = some suffix708 := by decide +kernel

private theorem ok_root_8_0_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix708 = some suffix741 := by decide +kernel

private theorem ok_root_8_0_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix741 = some suffix774 := by decide +kernel

private theorem ok_root_8_0_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix774 = some suffix775 := by decide +kernel

private theorem ok_root_8_0_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix775 = some suffix776 := by decide +kernel

private theorem ok_root_8_0_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_8_0_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix777 = some suffix778 := by decide +kernel

private theorem ok_root_8_0_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix778 = some suffix779 := by decide +kernel

private theorem ok_root_8_0_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix779 = some suffix780 := by decide +kernel

private theorem ok_root_8_0_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix780 = some suffix781 := by decide +kernel

private theorem ok_root_8_0_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix781 = some suffix782 := by decide +kernel

private theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.l suffix522 = some suffix782 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.l suffix523 = some suffix782
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_8_0_5_b20_b0
            · exact ok_root_8_0_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
            · exact ok_root_8_0_5_b20_b2
            · exact ok_root_8_0_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
            · exact ok_root_8_0_5_b20_b4
            · exact ok_root_8_0_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_8_0_5_b20_b6
            · exact ok_root_8_0_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_0_5_b20_b8
            · exact ok_root_8_0_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_0_5_b20_b10
            · exact ok_root_8_0_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_8_0_5_b20_b12
            · exact ok_root_8_0_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix607)
            · exact ok_root_8_0_5_b20_b14
            · exact ok_root_8_0_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_8_0_5_b20_b16
            · exact ok_root_8_0_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_8_0_5_b20_b18
            · exact ok_root_8_0_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
            · exact ok_root_8_0_5_b20_b20
            · exact ok_root_8_0_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
            · exact ok_root_8_0_5_b20_b22
            · exact ok_root_8_0_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_8_0_5_b20_b24
            · exact ok_root_8_0_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_8_0_5_b20_b26
            · exact ok_root_8_0_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_8_0_5_b20_b28
            · exact ok_root_8_0_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
            · exact ok_root_8_0_5_b20_b30
            · exact ok_root_8_0_5_b20_b31

private theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.l T5_5.r suffix782 = some suffix792 := by decide +kernel

private theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.l suffix792 = some suffix801 := by decide +kernel

private theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_8.r T4_0.r T5_5.r suffix801 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.l suffix806 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.l T5_5.r suffix806 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.l suffix806 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.l T4_0.r T5_5.r suffix806 = some suffix806 := by decide +kernel

private theorem ok_root_8_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.l suffix806 = some suffix809 := by decide +kernel

private theorem ok_root_8_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.l T5_5.r suffix809 = some suffix809 := by decide +kernel

private theorem ok_root_8_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.l suffix809 = some suffix809 := by decide +kernel

private theorem ok_root_8_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_8.r T4_0.r T5_5.r suffix809 = some suffix809 := by decide +kernel

private theorem ok_root_8_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_5.v) T1_8 T2_8 T3_8 T4_0 T5_5 suffix508 = some suffix809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_8 T4_0 T5_5 suffix509 = some suffix809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_0_5_b0
            · exact ok_root_8_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_0_5_b2
            · exact ok_root_8_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
            · exact ok_root_8_0_5_b4
            · exact ok_root_8_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b6
            · exact ok_root_8_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b8
            · exact ok_root_8_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b10
            · exact ok_root_8_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b12
            · exact ok_root_8_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_8_0_5_b14
            · exact ok_root_8_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_8_0_5_b16
            · exact ok_root_8_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_8_0_5_b18
            · exact ok_root_8_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_8_0_5_b20
            · exact ok_root_8_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
            · exact ok_root_8_0_5_b22
            · exact ok_root_8_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_5_b24
            · exact ok_root_8_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_5_b26
            · exact ok_root_8_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
            · exact ok_root_8_0_5_b28
            · exact ok_root_8_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
            · exact ok_root_8_0_5_b30
            · exact ok_root_8_0_5_b31

private theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix810 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix810 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix810 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix810 = some suffix810 := by decide +kernel

private theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix810 = some suffix810 := by decide +kernel

private theorem ok_root_8_0 : run_root_8 T4_0 suffix386 = some suffix810 := by
  have h12 : allH [] run_root_8_0 suffix810 = some suffix810 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

private theorem ok_root_8_1 : run_root_8 T4_1 suffix810 = some suffix812 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix812 = some suffix820 := by decide +kernel

private noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_8 T3_8 T4_11 v

private theorem ok_root_8_11_0 : run_root_8_11 T5_0 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_8_11_1 : run_root_8_11 T5_1 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix820 = some suffix820 := by decide +kernel

private theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix820 = some suffix824 := by decide +kernel

private theorem ok_root_8_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.l suffix825 = some suffix826 := by decide +kernel

private theorem ok_root_8_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.l T5_4.r suffix826 = some suffix827 := by decide +kernel

private theorem ok_root_8_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.l suffix827 = some suffix827 := by decide +kernel

private theorem ok_root_8_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.l T4_11.r T5_4.r suffix827 = some suffix828 := by decide +kernel

private theorem ok_root_8_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.l suffix828 = some suffix829 := by decide +kernel

private theorem ok_root_8_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.l T5_4.r suffix829 = some suffix830 := by decide +kernel

private theorem ok_root_8_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.l suffix830 = some suffix831 := by decide +kernel

private theorem ok_root_8_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_8.r T4_11.r T5_4.r suffix831 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.l T5_4.r suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.l T4_11.r T5_4.r suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.l T5_4.r suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_8.r T4_11.r T5_4.r suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_8_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.l suffix840 = some suffix847 := by decide +kernel

private theorem ok_root_8_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.l T5_4.r suffix847 = some suffix880 := by decide +kernel

private theorem ok_root_8_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.l suffix880 = some suffix884 := by decide +kernel

private theorem ok_root_8_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.l T4_11.r T5_4.r suffix884 = some suffix920 := by decide +kernel

private theorem ok_root_8_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.l suffix920 = some suffix963 := by decide +kernel

private theorem ok_root_8_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.r T4_11.l T5_4.r suffix963 = some suffix1086 := by decide +kernel

private theorem ok_root_8_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.l suffix1086 = some suffix1130 := by decide +kernel

private theorem ok_root_8_11_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_8_11_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_8_11_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1133 = some suffix1134 := by decide +kernel

private theorem ok_root_8_11_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1134 = some suffix1135 := by decide +kernel

private theorem ok_root_8_11_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1135 = some suffix1136 := by decide +kernel

private theorem ok_root_8_11_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1136 = some suffix1137 := by decide +kernel

private theorem ok_root_8_11_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_8_11_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1138 = some suffix1171 := by decide +kernel

private theorem ok_root_8_11_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1171 = some suffix1172 := by decide +kernel

private theorem ok_root_8_11_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1172 = some suffix1173 := by decide +kernel

private theorem ok_root_8_11_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1173 = some suffix1173 := by decide +kernel

private theorem ok_root_8_11_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1173 = some suffix1174 := by decide +kernel

private theorem ok_root_8_11_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1174 = some suffix1175 := by decide +kernel

private theorem ok_root_8_11_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1175 = some suffix1176 := by decide +kernel

private theorem ok_root_8_11_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1176 = some suffix1177 := by decide +kernel

private theorem ok_root_8_11_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix1177 = some suffix1178 := by decide +kernel

private theorem ok_root_8_11_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.l suffix1178 = some suffix1211 := by decide +kernel

private theorem ok_root_8_11_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.l T5_4.r.r suffix1211 = some suffix1244 := by decide +kernel

private theorem ok_root_8_11_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.l suffix1244 = some suffix1275 := by decide +kernel

private theorem ok_root_8_11_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.l T4_11.r.r T5_4.r.r suffix1275 = some suffix1308 := by decide +kernel

private theorem ok_root_8_11_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.l suffix1308 = some suffix1341 := by decide +kernel

private theorem ok_root_8_11_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.l T5_4.r.r suffix1341 = some suffix1374 := by decide +kernel

private theorem ok_root_8_11_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.l suffix1374 = some suffix1407 := by decide +kernel

private theorem ok_root_8_11_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_8.r.r T4_11.r.r T5_4.r.r suffix1407 = some suffix1440 := by decide +kernel

private theorem ok_root_8_11_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.l suffix1440 = some suffix1441 := by decide +kernel

private theorem ok_root_8_11_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.l T5_4.r.r suffix1441 = some suffix1442 := by decide +kernel

private theorem ok_root_8_11_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.l suffix1442 = some suffix1443 := by decide +kernel

private theorem ok_root_8_11_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.l T4_11.r.r T5_4.r.r suffix1443 = some suffix1444 := by decide +kernel

private theorem ok_root_8_11_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.l suffix1444 = some suffix1445 := by decide +kernel

private theorem ok_root_8_11_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.l T5_4.r.r suffix1445 = some suffix1446 := by decide +kernel

private theorem ok_root_8_11_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.l suffix1446 = some suffix1447 := by decide +kernel

private theorem ok_root_8_11_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_8.r.r T4_11.r.r T5_4.r.r suffix1447 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.r suffix1130 = some suffix1448 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_8.r T4_11.r T5_4.r suffix1131 = some suffix1448
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_8_11_4_b23_b0
            · exact ok_root_8_11_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_8_11_4_b23_b2
            · exact ok_root_8_11_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_8_11_4_b23_b4
            · exact ok_root_8_11_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_8_11_4_b23_b6
            · exact ok_root_8_11_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
            · exact ok_root_8_11_4_b23_b8
            · exact ok_root_8_11_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
            · exact ok_root_8_11_4_b23_b10
            · exact ok_root_8_11_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1175)
            · exact ok_root_8_11_4_b23_b12
            · exact ok_root_8_11_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
            · exact ok_root_8_11_4_b23_b14
            · exact ok_root_8_11_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_8_11_4_b23_b16
            · exact ok_root_8_11_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_8_11_4_b23_b18
            · exact ok_root_8_11_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1341)
            · exact ok_root_8_11_4_b23_b20
            · exact ok_root_8_11_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_8_11_4_b23_b22
            · exact ok_root_8_11_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1441)
            · exact ok_root_8_11_4_b23_b24
            · exact ok_root_8_11_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
            · exact ok_root_8_11_4_b23_b26
            · exact ok_root_8_11_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_8_11_4_b23_b28
            · exact ok_root_8_11_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_11_4_b23_b30
            · exact ok_root_8_11_4_b23_b31

private theorem ok_root_8_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.l suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.l T5_4.r suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.l suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.l T4_11.r T5_4.r suffix1448 = some suffix1448 := by decide +kernel

private theorem ok_root_8_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.l suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_8_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.l T5_4.r suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_8_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.l suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_8_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_8.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_8.r T4_11.r T5_4.r suffix1451 = some suffix1452 := by decide +kernel

private theorem ok_root_8_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_8.v).add T4_11.v).add T5_4.v) T1_8 T2_8 T3_8 T4_11 T5_4 suffix824 = some suffix1452 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_8 T4_11 T5_4 suffix825 = some suffix1452
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix826)
            · exact ok_root_8_11_4_b0
            · exact ok_root_8_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_8_11_4_b2
            · exact ok_root_8_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_8_11_4_b4
            · exact ok_root_8_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix831)
            · exact ok_root_8_11_4_b6
            · exact ok_root_8_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b8
            · exact ok_root_8_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b10
            · exact ok_root_8_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b12
            · exact ok_root_8_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_11_4_b14
            · exact ok_root_8_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
            · exact ok_root_8_11_4_b16
            · exact ok_root_8_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_8_11_4_b18
            · exact ok_root_8_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_11_4_b20
            · exact ok_root_8_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_8_11_4_b22
            · exact ok_root_8_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_4_b24
            · exact ok_root_8_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_11_4_b26
            · exact ok_root_8_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_8_11_4_b28
            · exact ok_root_8_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_11_4_b30
            · exact ok_root_8_11_4_b31

private theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix1452 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix820 = some suffix1660 := by
  have h12 : allH [] run_root_8_11 suffix1660 = some suffix1660 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

private theorem ok_root_8 : run_root T3_8 suffix386 = some suffix1660 := by
  have h12 : allH [] run_root_8 suffix1660 = some suffix1660 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add v.v) T1_8 T2_8 T3_9 v L5

private noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_8 T3_9 T4_0 v

private theorem ok_root_9_0_0 : run_root_9_0 T5_0 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_9_0_1 : run_root_9_0 T5_1 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_9_0_2 : run_root_9_0 T5_2 suffix1660 = some suffix1660 := by decide +kernel

private theorem ok_root_9_0_3 : run_root_9_0 T5_3 suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_9_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.l suffix1662 = some suffix1663 := by decide +kernel

private theorem ok_root_9_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_4.r suffix1663 = some suffix1672 := by decide +kernel

private theorem ok_root_9_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.l suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_9_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_4.r suffix1672 = some suffix1673 := by decide +kernel

private theorem ok_root_9_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.l suffix1673 = some suffix1673 := by decide +kernel

private theorem ok_root_9_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_4.r suffix1673 = some suffix1676 := by decide +kernel

private theorem ok_root_9_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.l suffix1676 = some suffix1676 := by decide +kernel

private theorem ok_root_9_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_4.r suffix1676 = some suffix1677 := by decide +kernel

private theorem ok_root_9_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.l suffix1677 = some suffix1677 := by decide +kernel

private theorem ok_root_9_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_4.r suffix1677 = some suffix1678 := by decide +kernel

private theorem ok_root_9_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.l suffix1678 = some suffix1678 := by decide +kernel

private theorem ok_root_9_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_4.r suffix1678 = some suffix1678 := by decide +kernel

private theorem ok_root_9_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.l suffix1678 = some suffix1678 := by decide +kernel

private theorem ok_root_9_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_4.r suffix1678 = some suffix1679 := by decide +kernel

private theorem ok_root_9_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.l suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_9_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_4.r suffix1679 = some suffix1679 := by decide +kernel

private theorem ok_root_9_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.l suffix1679 = some suffix1688 := by decide +kernel

private theorem ok_root_9_0_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix1689 = some suffix1690 := by decide +kernel

private theorem ok_root_9_0_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix1690 = some suffix1723 := by decide +kernel

private theorem ok_root_9_0_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix1723 = some suffix1724 := by decide +kernel

private theorem ok_root_9_0_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix1724 = some suffix1725 := by decide +kernel

private theorem ok_root_9_0_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix1725 = some suffix1726 := by decide +kernel

private theorem ok_root_9_0_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix1726 = some suffix1756 := by decide +kernel

private theorem ok_root_9_0_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_9_0_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_9_0_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix1758 = some suffix1759 := by decide +kernel

private theorem ok_root_9_0_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix1759 = some suffix1760 := by decide +kernel

private theorem ok_root_9_0_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix1760 = some suffix1761 := by decide +kernel

private theorem ok_root_9_0_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix1761 = some suffix1762 := by decide +kernel

private theorem ok_root_9_0_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix1762 = some suffix1763 := by decide +kernel

private theorem ok_root_9_0_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix1763 = some suffix1764 := by decide +kernel

private theorem ok_root_9_0_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix1764 = some suffix1765 := by decide +kernel

private theorem ok_root_9_0_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix1765 = some suffix1766 := by decide +kernel

private theorem ok_root_9_0_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.l suffix1766 = some suffix1799 := by decide +kernel

private theorem ok_root_9_0_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_4.r.r suffix1799 = some suffix1832 := by decide +kernel

private theorem ok_root_9_0_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.l suffix1832 = some suffix1833 := by decide +kernel

private theorem ok_root_9_0_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_4.r.r suffix1833 = some suffix1866 := by decide +kernel

private theorem ok_root_9_0_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.l suffix1866 = some suffix1896 := by decide +kernel

private theorem ok_root_9_0_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_4.r.r suffix1896 = some suffix1929 := by decide +kernel

private theorem ok_root_9_0_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.l suffix1929 = some suffix1930 := by decide +kernel

private theorem ok_root_9_0_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_4.r.r suffix1930 = some suffix1963 := by decide +kernel

private theorem ok_root_9_0_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.l suffix1963 = some suffix1964 := by decide +kernel

private theorem ok_root_9_0_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_4.r.r suffix1964 = some suffix1997 := by decide +kernel

private theorem ok_root_9_0_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.l suffix1997 = some suffix1998 := by decide +kernel

private theorem ok_root_9_0_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_4.r.r suffix1998 = some suffix2025 := by decide +kernel

private theorem ok_root_9_0_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.l suffix2025 = some suffix2026 := by decide +kernel

private theorem ok_root_9_0_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_4.r.r suffix2026 = some suffix2059 := by decide +kernel

private theorem ok_root_9_0_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.l suffix2059 = some suffix2060 := by decide +kernel

private theorem ok_root_9_0_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_4.r.r suffix2060 = some suffix2093 := by decide +kernel

private theorem ok_root_9_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.r suffix1688 = some suffix2093 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_0.l T5_4.r suffix1689 = some suffix2093
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
            · exact ok_root_9_0_4_b17_b0
            · exact ok_root_9_0_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_9_0_4_b17_b2
            · exact ok_root_9_0_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1726)
            · exact ok_root_9_0_4_b17_b4
            · exact ok_root_9_0_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_0_4_b17_b6
            · exact ok_root_9_0_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1759)
            · exact ok_root_9_0_4_b17_b8
            · exact ok_root_9_0_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_9_0_4_b17_b10
            · exact ok_root_9_0_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
            · exact ok_root_9_0_4_b17_b12
            · exact ok_root_9_0_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
            · exact ok_root_9_0_4_b17_b14
            · exact ok_root_9_0_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_9_0_4_b17_b16
            · exact ok_root_9_0_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_9_0_4_b17_b18
            · exact ok_root_9_0_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_9_0_4_b17_b20
            · exact ok_root_9_0_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_9_0_4_b17_b22
            · exact ok_root_9_0_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_9_0_4_b17_b24
            · exact ok_root_9_0_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
            · exact ok_root_9_0_4_b17_b26
            · exact ok_root_9_0_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_9_0_4_b17_b28
            · exact ok_root_9_0_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2060)
            · exact ok_root_9_0_4_b17_b30
            · exact ok_root_9_0_4_b17_b31

private theorem ok_root_9_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.l suffix2093 = some suffix2094 := by decide +kernel

private theorem ok_root_9_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_4.r suffix2094 = some suffix2107 := by decide +kernel

private theorem ok_root_9_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.l suffix2107 = some suffix2108 := by decide +kernel

private theorem ok_root_9_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_4.r suffix2108 = some suffix2211 := by decide +kernel

private theorem ok_root_9_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.l suffix2211 = some suffix2212 := by decide +kernel

private theorem ok_root_9_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_4.r suffix2212 = some suffix2224 := by decide +kernel

private theorem ok_root_9_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.l suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_9_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_4.r suffix2225 = some suffix2238 := by decide +kernel

private theorem ok_root_9_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.l suffix2238 = some suffix2238 := by decide +kernel

private theorem ok_root_9_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_4.r suffix2238 = some suffix2239 := by decide +kernel

private theorem ok_root_9_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.l suffix2239 = some suffix2240 := by decide +kernel

private theorem ok_root_9_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_4.r suffix2240 = some suffix2252 := by decide +kernel

private theorem ok_root_9_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.l suffix2252 = some suffix2252 := by decide +kernel

private theorem ok_root_9_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_4.r suffix2252 = some suffix2255 := by decide +kernel

private theorem ok_root_9_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_4.v) T1_8 T2_8 T3_9 T4_0 T5_4 suffix1661 = some suffix2255 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_9 T4_0 T5_4 suffix1662 = some suffix2255
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
            · exact ok_root_9_0_4_b0
            · exact ok_root_9_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_0_4_b2
            · exact ok_root_9_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_9_0_4_b4
            · exact ok_root_9_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_9_0_4_b6
            · exact ok_root_9_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_9_0_4_b8
            · exact ok_root_9_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_9_0_4_b10
            · exact ok_root_9_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_9_0_4_b12
            · exact ok_root_9_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
            · exact ok_root_9_0_4_b14
            · exact ok_root_9_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1688)
            · exact ok_root_9_0_4_b16
            · exact ok_root_9_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_9_0_4_b18
            · exact ok_root_9_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
            · exact ok_root_9_0_4_b20
            · exact ok_root_9_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_9_0_4_b22
            · exact ok_root_9_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_9_0_4_b24
            · exact ok_root_9_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_9_0_4_b26
            · exact ok_root_9_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
            · exact ok_root_9_0_4_b28
            · exact ok_root_9_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
            · exact ok_root_9_0_4_b30
            · exact ok_root_9_0_4_b31

private theorem ok_root_9_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.l suffix2256 = some suffix2269 := by decide +kernel

private theorem ok_root_9_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.l T5_5.r suffix2269 = some suffix2272 := by decide +kernel

private theorem ok_root_9_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.l suffix2272 = some suffix2277 := by decide +kernel

private theorem ok_root_9_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.l T4_0.r T5_5.r suffix2277 = some suffix2279 := by decide +kernel

private theorem ok_root_9_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.l suffix2279 = some suffix2284 := by decide +kernel

private theorem ok_root_9_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.l T5_5.r suffix2284 = some suffix2284 := by decide +kernel

private theorem ok_root_9_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.l suffix2284 = some suffix2287 := by decide +kernel

private theorem ok_root_9_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.l T3_9.r T4_0.r T5_5.r suffix2287 = some suffix2288 := by decide +kernel

private theorem ok_root_9_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.l suffix2288 = some suffix2289 := by decide +kernel

private theorem ok_root_9_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.l T5_5.r suffix2289 = some suffix2289 := by decide +kernel

private theorem ok_root_9_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.l suffix2289 = some suffix2289 := by decide +kernel

private theorem ok_root_9_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.l T4_0.r T5_5.r suffix2289 = some suffix2289 := by decide +kernel

private theorem ok_root_9_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.l suffix2289 = some suffix2290 := by decide +kernel

private theorem ok_root_9_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.l T5_5.r suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_9_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.l suffix2290 = some suffix2291 := by decide +kernel

private theorem ok_root_9_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_8.r T3_9.r T4_0.r T5_5.r suffix2291 = some suffix2291 := by decide +kernel

private theorem ok_root_9_0_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix2292 = some suffix2325 := by decide +kernel

private theorem ok_root_9_0_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix2325 = some suffix2356 := by decide +kernel

private theorem ok_root_9_0_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix2356 = some suffix2389 := by decide +kernel

private theorem ok_root_9_0_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix2389 = some suffix2421 := by decide +kernel

private theorem ok_root_9_0_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_9_0_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix2454 = some suffix2471 := by decide +kernel

private theorem ok_root_9_0_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix2471 = some suffix2504 := by decide +kernel

private theorem ok_root_9_0_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix2504 = some suffix2535 := by decide +kernel

private theorem ok_root_9_0_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix2535 = some suffix2536 := by decide +kernel

private theorem ok_root_9_0_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_9_0_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix2537 = some suffix2538 := by decide +kernel

private theorem ok_root_9_0_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_9_0_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix2539 = some suffix2540 := by decide +kernel

private theorem ok_root_9_0_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix2540 = some suffix2541 := by decide +kernel

private theorem ok_root_9_0_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix2541 = some suffix2566 := by decide +kernel

private theorem ok_root_9_0_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix2566 = some suffix2585 := by decide +kernel

private theorem ok_root_9_0_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.l suffix2585 = some suffix2618 := by decide +kernel

private theorem ok_root_9_0_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.l T5_5.l.r suffix2618 = some suffix2651 := by decide +kernel

private theorem ok_root_9_0_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.l suffix2651 = some suffix2684 := by decide +kernel

private theorem ok_root_9_0_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.l.r T5_5.l.r suffix2684 = some suffix2717 := by decide +kernel

private theorem ok_root_9_0_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.l suffix2717 = some suffix2750 := by decide +kernel

private theorem ok_root_9_0_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.l T5_5.l.r suffix2750 = some suffix2781 := by decide +kernel

private theorem ok_root_9_0_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.l suffix2781 = some suffix2814 := by decide +kernel

private theorem ok_root_9_0_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.l.r T5_5.l.r suffix2814 = some suffix2847 := by decide +kernel

private theorem ok_root_9_0_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.l suffix2847 = some suffix2880 := by decide +kernel

private theorem ok_root_9_0_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.l T5_5.l.r suffix2880 = some suffix2912 := by decide +kernel

private theorem ok_root_9_0_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.l suffix2912 = some suffix2945 := by decide +kernel

private theorem ok_root_9_0_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.l.r T5_5.l.r suffix2945 = some suffix2977 := by decide +kernel

private theorem ok_root_9_0_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.l suffix2977 = some suffix3010 := by decide +kernel

private theorem ok_root_9_0_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.l T5_5.l.r suffix3010 = some suffix3042 := by decide +kernel

private theorem ok_root_9_0_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.l suffix3042 = some suffix3075 := by decide +kernel

private theorem ok_root_9_0_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.l.r T5_5.l.r suffix3075 = some suffix3108 := by decide +kernel

private theorem ok_root_9_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.l suffix2291 = some suffix3108 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.l suffix2292 = some suffix3108
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
            · exact ok_root_9_0_5_b16_b0
            · exact ok_root_9_0_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
            · exact ok_root_9_0_5_b16_b2
            · exact ok_root_9_0_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
            · exact ok_root_9_0_5_b16_b4
            · exact ok_root_9_0_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_9_0_5_b16_b6
            · exact ok_root_9_0_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
            · exact ok_root_9_0_5_b16_b8
            · exact ok_root_9_0_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_9_0_5_b16_b10
            · exact ok_root_9_0_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
            · exact ok_root_9_0_5_b16_b12
            · exact ok_root_9_0_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_9_0_5_b16_b14
            · exact ok_root_9_0_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2618)
            · exact ok_root_9_0_5_b16_b16
            · exact ok_root_9_0_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2684)
            · exact ok_root_9_0_5_b16_b18
            · exact ok_root_9_0_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_9_0_5_b16_b20
            · exact ok_root_9_0_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
            · exact ok_root_9_0_5_b16_b22
            · exact ok_root_9_0_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_9_0_5_b16_b24
            · exact ok_root_9_0_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_9_0_5_b16_b26
            · exact ok_root_9_0_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_9_0_5_b16_b28
            · exact ok_root_9_0_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_9_0_5_b16_b30
            · exact ok_root_9_0_5_b16_b31

private theorem ok_root_9_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.l T4_0.l T5_5.r suffix3108 = some suffix3191 := by decide +kernel

private theorem ok_root_9_0_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix3192 = some suffix3208 := by decide +kernel

private theorem ok_root_9_0_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix3208 = some suffix3228 := by decide +kernel

private theorem ok_root_9_0_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix3228 = some suffix3228 := by decide +kernel

private theorem ok_root_9_0_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix3228 = some suffix3229 := by decide +kernel

private theorem ok_root_9_0_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix3229 = some suffix3254 := by decide +kernel

private theorem ok_root_9_0_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix3254 = some suffix3281 := by decide +kernel

private theorem ok_root_9_0_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_9_0_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_9_0_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix3283 = some suffix3284 := by decide +kernel

private theorem ok_root_9_0_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r suffix3284 = some suffix3285 := by decide +kernel

private theorem ok_root_9_0_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l suffix3285 = some suffix3285 := by decide +kernel

private theorem ok_root_9_0_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r suffix3285 = some suffix3285 := by decide +kernel

private theorem ok_root_9_0_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l suffix3285 = some suffix3293 := by decide +kernel

private theorem ok_root_9_0_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r suffix3293 = some suffix3303 := by decide +kernel

private theorem ok_root_9_0_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_9_0_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r suffix3304 = some suffix3305 := by decide +kernel

private theorem ok_root_9_0_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.l suffix3305 = some suffix3337 := by decide +kernel

private theorem ok_root_9_0_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.l T5_5.l.r suffix3337 = some suffix3370 := by decide +kernel

private theorem ok_root_9_0_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.l suffix3370 = some suffix3371 := by decide +kernel

private theorem ok_root_9_0_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_0.r.r T5_5.l.r suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_9_0_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.l suffix3372 = some suffix3405 := by decide +kernel

private theorem ok_root_9_0_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.l T5_5.l.r suffix3405 = some suffix3438 := by decide +kernel

private theorem ok_root_9_0_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.l suffix3438 = some suffix3439 := by decide +kernel

private theorem ok_root_9_0_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_0.r.r T5_5.l.r suffix3439 = some suffix3460 := by decide +kernel

private theorem ok_root_9_0_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.l suffix3460 = some suffix3461 := by decide +kernel

private theorem ok_root_9_0_5_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.l T5_5.l.r suffix3461 = some suffix3462 := by decide +kernel

private theorem ok_root_9_0_5_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.l suffix3462 = some suffix3463 := by decide +kernel

private theorem ok_root_9_0_5_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_0.r.r T5_5.l.r suffix3463 = some suffix3464 := by decide +kernel

private theorem ok_root_9_0_5_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.l suffix3464 = some suffix3496 := by decide +kernel

private theorem ok_root_9_0_5_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.r.l T5_5.l.r suffix3496 = some suffix3529 := by decide +kernel

private theorem ok_root_9_0_5_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.l suffix3529 = some suffix3530 := by decide +kernel

private theorem ok_root_9_0_5_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_0.r.r T5_5.l.r suffix3530 = some suffix3542 := by decide +kernel

private theorem ok_root_9_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_5.l suffix3191 = some suffix3542 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_0.r T5_5.l suffix3192 = some suffix3542
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3208)
            · exact ok_root_9_0_5_b18_b0
            · exact ok_root_9_0_5_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_9_0_5_b18_b2
            · exact ok_root_9_0_5_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3254)
            · exact ok_root_9_0_5_b18_b4
            · exact ok_root_9_0_5_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
            · exact ok_root_9_0_5_b18_b6
            · exact ok_root_9_0_5_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
            · exact ok_root_9_0_5_b18_b8
            · exact ok_root_9_0_5_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
            · exact ok_root_9_0_5_b18_b10
            · exact ok_root_9_0_5_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_9_0_5_b18_b12
            · exact ok_root_9_0_5_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_9_0_5_b18_b14
            · exact ok_root_9_0_5_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
            · exact ok_root_9_0_5_b18_b16
            · exact ok_root_9_0_5_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
            · exact ok_root_9_0_5_b18_b18
            · exact ok_root_9_0_5_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
            · exact ok_root_9_0_5_b18_b20
            · exact ok_root_9_0_5_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
            · exact ok_root_9_0_5_b18_b22
            · exact ok_root_9_0_5_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3461)
            · exact ok_root_9_0_5_b18_b24
            · exact ok_root_9_0_5_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3463)
            · exact ok_root_9_0_5_b18_b26
            · exact ok_root_9_0_5_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3496)
            · exact ok_root_9_0_5_b18_b28
            · exact ok_root_9_0_5_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
            · exact ok_root_9_0_5_b18_b30
            · exact ok_root_9_0_5_b18_b31

private theorem ok_root_9_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.l T4_0.r T5_5.r suffix3542 = some suffix3683 := by decide +kernel

private theorem ok_root_9_0_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.l suffix3684 = some suffix3685 := by decide +kernel

private theorem ok_root_9_0_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.r suffix3685 = some suffix3686 := by decide +kernel

private theorem ok_root_9_0_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.l suffix3686 = some suffix3711 := by decide +kernel

private theorem ok_root_9_0_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.r suffix3711 = some suffix3722 := by decide +kernel

private theorem ok_root_9_0_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.l suffix3722 = some suffix3722 := by decide +kernel

private theorem ok_root_9_0_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.r suffix3722 = some suffix3722 := by decide +kernel

private theorem ok_root_9_0_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.l suffix3722 = some suffix3723 := by decide +kernel

private theorem ok_root_9_0_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.r suffix3723 = some suffix3724 := by decide +kernel

private theorem ok_root_9_0_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.l suffix3724 = some suffix3725 := by decide +kernel

private theorem ok_root_9_0_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.r suffix3725 = some suffix3726 := by decide +kernel

private theorem ok_root_9_0_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.l suffix3726 = some suffix3743 := by decide +kernel

private theorem ok_root_9_0_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.r suffix3743 = some suffix3752 := by decide +kernel

private theorem ok_root_9_0_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.l suffix3752 = some suffix3753 := by decide +kernel

private theorem ok_root_9_0_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.r suffix3753 = some suffix3753 := by decide +kernel

private theorem ok_root_9_0_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.l suffix3753 = some suffix3754 := by decide +kernel

private theorem ok_root_9_0_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.r suffix3754 = some suffix3755 := by decide +kernel

private theorem ok_root_9_0_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.l suffix3755 = some suffix3785 := by decide +kernel

private theorem ok_root_9_0_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.l.l T5_5.l.r suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_9_0_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.l suffix3786 = some suffix3819 := by decide +kernel

private theorem ok_root_9_0_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.l.r T5_5.l.r suffix3819 = some suffix3849 := by decide +kernel

private theorem ok_root_9_0_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.l suffix3849 = some suffix3850 := by decide +kernel

private theorem ok_root_9_0_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.l.l T5_5.l.r suffix3850 = some suffix3851 := by decide +kernel

private theorem ok_root_9_0_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.l suffix3851 = some suffix3852 := by decide +kernel

private theorem ok_root_9_0_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.l.r T5_5.l.r suffix3852 = some suffix3853 := by decide +kernel

private theorem ok_root_9_0_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.l suffix3853 = some suffix3886 := by decide +kernel

private theorem ok_root_9_0_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.l.l T5_5.l.r suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_9_0_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.l suffix3887 = some suffix3920 := by decide +kernel

private theorem ok_root_9_0_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.l.r T5_5.l.r suffix3920 = some suffix3951 := by decide +kernel

private theorem ok_root_9_0_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.l suffix3951 = some suffix3952 := by decide +kernel

private theorem ok_root_9_0_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.l.l T5_5.l.r suffix3952 = some suffix3953 := by decide +kernel

private theorem ok_root_9_0_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.l suffix3953 = some suffix3954 := by decide +kernel

private theorem ok_root_9_0_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.l.r T5_5.l.r suffix3954 = some suffix3955 := by decide +kernel

private theorem ok_root_9_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_5.l suffix3683 = some suffix3955 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.r T4_0.l T5_5.l suffix3684 = some suffix3955
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3755)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3685)
            · exact ok_root_9_0_5_b20_b0
            · exact ok_root_9_0_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3711)
            · exact ok_root_9_0_5_b20_b2
            · exact ok_root_9_0_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
            · exact ok_root_9_0_5_b20_b4
            · exact ok_root_9_0_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3723)
            · exact ok_root_9_0_5_b20_b6
            · exact ok_root_9_0_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_9_0_5_b20_b8
            · exact ok_root_9_0_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3743)
            · exact ok_root_9_0_5_b20_b10
            · exact ok_root_9_0_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3753)
            · exact ok_root_9_0_5_b20_b12
            · exact ok_root_9_0_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3754)
            · exact ok_root_9_0_5_b20_b14
            · exact ok_root_9_0_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_9_0_5_b20_b16
            · exact ok_root_9_0_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
            · exact ok_root_9_0_5_b20_b18
            · exact ok_root_9_0_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
            · exact ok_root_9_0_5_b20_b20
            · exact ok_root_9_0_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_9_0_5_b20_b22
            · exact ok_root_9_0_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
            · exact ok_root_9_0_5_b20_b24
            · exact ok_root_9_0_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
            · exact ok_root_9_0_5_b20_b26
            · exact ok_root_9_0_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
            · exact ok_root_9_0_5_b20_b28
            · exact ok_root_9_0_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
            · exact ok_root_9_0_5_b20_b30
            · exact ok_root_9_0_5_b20_b31

private theorem ok_root_9_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.r T4_0.l T5_5.r suffix3955 = some suffix3979 := by decide +kernel

private theorem ok_root_9_0_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.l suffix3980 = some suffix3996 := by decide +kernel

private theorem ok_root_9_0_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.r suffix3996 = some suffix4014 := by decide +kernel

private theorem ok_root_9_0_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.l suffix4014 = some suffix4015 := by decide +kernel

private theorem ok_root_9_0_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.r suffix4015 = some suffix4016 := by decide +kernel

private theorem ok_root_9_0_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.l suffix4016 = some suffix4017 := by decide +kernel

private theorem ok_root_9_0_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.r suffix4017 = some suffix4018 := by decide +kernel

private theorem ok_root_9_0_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.l suffix4018 = some suffix4018 := by decide +kernel

private theorem ok_root_9_0_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.r suffix4018 = some suffix4019 := by decide +kernel

private theorem ok_root_9_0_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.l suffix4019 = some suffix4028 := by decide +kernel

private theorem ok_root_9_0_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.r suffix4028 = some suffix4040 := by decide +kernel

private theorem ok_root_9_0_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.l suffix4040 = some suffix4041 := by decide +kernel

private theorem ok_root_9_0_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.r suffix4041 = some suffix4042 := by decide +kernel

private theorem ok_root_9_0_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.l suffix4042 = some suffix4043 := by decide +kernel

private theorem ok_root_9_0_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.r suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_9_0_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_9_0_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.r suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_9_0_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.l suffix4046 = some suffix4079 := by decide +kernel

private theorem ok_root_9_0_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.r.l T5_5.l.r suffix4079 = some suffix4112 := by decide +kernel

private theorem ok_root_9_0_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.l suffix4112 = some suffix4113 := by decide +kernel

private theorem ok_root_9_0_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.l T4_0.r.r T5_5.l.r suffix4113 = some suffix4137 := by decide +kernel

private theorem ok_root_9_0_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.l suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_9_0_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.r.l T5_5.l.r suffix4138 = some suffix4152 := by decide +kernel

private theorem ok_root_9_0_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.l suffix4152 = some suffix4153 := by decide +kernel

private theorem ok_root_9_0_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.l T3_9.r.r T4_0.r.r T5_5.l.r suffix4153 = some suffix4154 := by decide +kernel

private theorem ok_root_9_0_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.l suffix4154 = some suffix4187 := by decide +kernel

private theorem ok_root_9_0_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.r.l T5_5.l.r suffix4187 = some suffix4220 := by decide +kernel

private theorem ok_root_9_0_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.l suffix4220 = some suffix4221 := by decide +kernel

private theorem ok_root_9_0_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.l T4_0.r.r T5_5.l.r suffix4221 = some suffix4245 := by decide +kernel

private theorem ok_root_9_0_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.l suffix4245 = some suffix4264 := by decide +kernel

private theorem ok_root_9_0_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.r.l T5_5.l.r suffix4264 = some suffix4289 := by decide +kernel

private theorem ok_root_9_0_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.l suffix4289 = some suffix4290 := by decide +kernel

private theorem ok_root_9_0_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_0.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_8.l.r T3_9.r.r T4_0.r.r T5_5.l.r suffix4290 = some suffix4305 := by decide +kernel

private theorem ok_root_9_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_5.l suffix3979 = some suffix4305 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.r T4_0.r T5_5.l suffix3980 = some suffix4305
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
            · exact ok_root_9_0_5_b22_b0
            · exact ok_root_9_0_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
            · exact ok_root_9_0_5_b22_b2
            · exact ok_root_9_0_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4017)
            · exact ok_root_9_0_5_b22_b4
            · exact ok_root_9_0_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4018)
            · exact ok_root_9_0_5_b22_b6
            · exact ok_root_9_0_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
            · exact ok_root_9_0_5_b22_b8
            · exact ok_root_9_0_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4041)
            · exact ok_root_9_0_5_b22_b10
            · exact ok_root_9_0_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_9_0_5_b22_b12
            · exact ok_root_9_0_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_9_0_5_b22_b14
            · exact ok_root_9_0_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
            · exact ok_root_9_0_5_b22_b16
            · exact ok_root_9_0_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
            · exact ok_root_9_0_5_b22_b18
            · exact ok_root_9_0_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_9_0_5_b22_b20
            · exact ok_root_9_0_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
            · exact ok_root_9_0_5_b22_b22
            · exact ok_root_9_0_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4187)
            · exact ok_root_9_0_5_b22_b24
            · exact ok_root_9_0_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
            · exact ok_root_9_0_5_b22_b26
            · exact ok_root_9_0_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
            · exact ok_root_9_0_5_b22_b28
            · exact ok_root_9_0_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
            · exact ok_root_9_0_5_b22_b30
            · exact ok_root_9_0_5_b22_b31

private theorem ok_root_9_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.l T3_9.r T4_0.r T5_5.r suffix4305 = some suffix4412 := by decide +kernel

private theorem ok_root_9_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_5.l suffix4412 = some suffix4449 := by decide +kernel

private theorem ok_root_9_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_9.l T4_0.l T5_5.r suffix4449 = some suffix4453 := by decide +kernel

private theorem ok_root_9_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_5.l suffix4453 = some suffix4462 := by decide +kernel

private theorem ok_root_9_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_9.l T4_0.r T5_5.r suffix4462 = some suffix4465 := by decide +kernel

private theorem ok_root_9_0_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_5.l suffix4465 = some suffix4529 := by decide +kernel

private theorem ok_root_9_0_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_8.r T3_9.r T4_0.l T5_5.r suffix4529 = some suffix4533 := by decide +kernel

private theorem ok_root_9_0_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_5.l suffix4533 = some suffix4623 := by decide +kernel

private theorem ok_root_9_0_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_8.r T3_9.r T4_0.r T5_5.r suffix4623 = some suffix4630 := by decide +kernel

private theorem ok_root_9_0_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_0.v).add T5_5.v) T1_8 T2_8 T3_9 T4_0 T5_5 suffix2255 = some suffix4630 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_9 T4_0 T5_5 suffix2256 = some suffix4630
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_9_0_5_b0
            · exact ok_root_9_0_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_0_5_b2
            · exact ok_root_9_0_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
            · exact ok_root_9_0_5_b4
            · exact ok_root_9_0_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_9_0_5_b6
            · exact ok_root_9_0_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_9_0_5_b8
            · exact ok_root_9_0_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_9_0_5_b10
            · exact ok_root_9_0_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_9_0_5_b12
            · exact ok_root_9_0_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_9_0_5_b14
            · exact ok_root_9_0_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3108)
            · exact ok_root_9_0_5_b16
            · exact ok_root_9_0_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
            · exact ok_root_9_0_5_b18
            · exact ok_root_9_0_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
            · exact ok_root_9_0_5_b20
            · exact ok_root_9_0_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_9_0_5_b22
            · exact ok_root_9_0_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4449)
            · exact ok_root_9_0_5_b24
            · exact ok_root_9_0_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
            · exact ok_root_9_0_5_b26
            · exact ok_root_9_0_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4529)
            · exact ok_root_9_0_5_b28
            · exact ok_root_9_0_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
            · exact ok_root_9_0_5_b30
            · exact ok_root_9_0_5_b31

private theorem ok_root_9_0_6 : run_root_9_0 T5_6 suffix4630 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0_7 : run_root_9_0 T5_7 suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0_8 : run_root_9_0 T5_8 suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0_9 : run_root_9_0 T5_9 suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0_10 : run_root_9_0 T5_10 suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0_11 : run_root_9_0 T5_11 suffix4635 = some suffix4635 := by decide +kernel

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1660 = some suffix4635 := by
  have h12 : allH [] run_root_9_0 suffix4635 = some suffix4635 := rfl
  have h11 := prepend (f := run_root_9_0) ok_root_9_0_11 h12
  have h10 := prepend (f := run_root_9_0) ok_root_9_0_10 h11
  have h9 := prepend (f := run_root_9_0) ok_root_9_0_9 h10
  have h8 := prepend (f := run_root_9_0) ok_root_9_0_8 h9
  have h7 := prepend (f := run_root_9_0) ok_root_9_0_7 h8
  have h6 := prepend (f := run_root_9_0) ok_root_9_0_6 h7
  have h5 := prepend (f := run_root_9_0) ok_root_9_0_5 h6
  have h4 := prepend (f := run_root_9_0) ok_root_9_0_4 h5
  have h3 := prepend (f := run_root_9_0) ok_root_9_0_3 h4
  have h2 := prepend (f := run_root_9_0) ok_root_9_0_2 h3
  have h1 := prepend (f := run_root_9_0) ok_root_9_0_1 h2
  have h0 := prepend (f := run_root_9_0) ok_root_9_0_0 h1
  exact h0

private theorem ok_root_9_1 : run_root_9 T4_1 suffix4635 = some suffix4667 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix4667 = some suffix4669 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix4669 = some suffix4672 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix4672 = some suffix4674 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4674 = some suffix4675 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix4675 = some suffix4676 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix4676 = some suffix4676 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix4676 = some suffix4676 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4676 = some suffix4676 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4676 = some suffix4679 := by decide +kernel

private noncomputable def run_root_9_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_11.v).add v.v) T1_8 T2_8 T3_9 T4_11 v

private theorem ok_root_9_11_0 : run_root_9_11 T5_0 suffix4679 = some suffix4679 := by decide +kernel

private theorem ok_root_9_11_1 : run_root_9_11 T5_1 suffix4679 = some suffix4679 := by decide +kernel

private theorem ok_root_9_11_2 : run_root_9_11 T5_2 suffix4679 = some suffix4679 := by decide +kernel

private theorem ok_root_9_11_3 : run_root_9_11 T5_3 suffix4679 = some suffix4681 := by decide +kernel

private theorem ok_root_9_11_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_11.l T5_4.l suffix4682 = some suffix4683 := by decide +kernel

private theorem ok_root_9_11_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_11.l T5_4.r suffix4683 = some suffix4684 := by decide +kernel

private theorem ok_root_9_11_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.l T4_11.r T5_4.l suffix4684 = some suffix4685 := by decide +kernel

private theorem ok_root_9_11_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.l T4_11.r T5_4.r suffix4685 = some suffix4693 := by decide +kernel

private theorem ok_root_9_11_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_11.l T5_4.l suffix4693 = some suffix4693 := by decide +kernel

private theorem ok_root_9_11_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_11.l T5_4.r suffix4693 = some suffix4693 := by decide +kernel

private theorem ok_root_9_11_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.l T3_9.r T4_11.r T5_4.l suffix4693 = some suffix4693 := by decide +kernel

private theorem ok_root_9_11_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.l T3_9.r T4_11.r T5_4.r suffix4693 = some suffix4694 := by decide +kernel

private theorem ok_root_9_11_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_11.l T5_4.l suffix4694 = some suffix4694 := by decide +kernel

private theorem ok_root_9_11_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_11.l T5_4.r suffix4694 = some suffix4694 := by decide +kernel

private theorem ok_root_9_11_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.l T4_11.r T5_4.l suffix4694 = some suffix4694 := by decide +kernel

private theorem ok_root_9_11_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.l T4_11.r T5_4.r suffix4694 = some suffix4695 := by decide +kernel

private theorem ok_root_9_11_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_11.l T5_4.l suffix4695 = some suffix4695 := by decide +kernel

private theorem ok_root_9_11_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_11.l T5_4.r suffix4695 = some suffix4695 := by decide +kernel

private theorem ok_root_9_11_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.l T2_8.r T3_9.r T4_11.r T5_4.l suffix4695 = some suffix4695 := by decide +kernel

private theorem ok_root_9_11_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.l T2_8.r T3_9.r T4_11.r T5_4.r suffix4695 = some suffix4695 := by decide +kernel

private theorem ok_root_9_11_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_11.l T5_4.l suffix4695 = some suffix4699 := by decide +kernel

private theorem ok_root_9_11_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_11.l T5_4.r suffix4699 = some suffix4713 := by decide +kernel

private theorem ok_root_9_11_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.l T4_11.r T5_4.l suffix4713 = some suffix4729 := by decide +kernel

private theorem ok_root_9_11_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.l suffix4730 = some suffix4731 := by decide +kernel

private theorem ok_root_9_11_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.r suffix4731 = some suffix4732 := by decide +kernel

private theorem ok_root_9_11_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.l suffix4732 = some suffix4733 := by decide +kernel

private theorem ok_root_9_11_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.r suffix4733 = some suffix4766 := by decide +kernel

private theorem ok_root_9_11_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.l suffix4766 = some suffix4767 := by decide +kernel

private theorem ok_root_9_11_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.r suffix4767 = some suffix4768 := by decide +kernel

private theorem ok_root_9_11_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.l suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_9_11_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.r suffix4769 = some suffix4770 := by decide +kernel

private theorem ok_root_9_11_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.l suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_9_11_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.r suffix4771 = some suffix4772 := by decide +kernel

private theorem ok_root_9_11_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.l suffix4772 = some suffix4773 := by decide +kernel

private theorem ok_root_9_11_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.r suffix4773 = some suffix4774 := by decide +kernel

private theorem ok_root_9_11_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.l suffix4774 = some suffix4775 := by decide +kernel

private theorem ok_root_9_11_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r suffix4775 = some suffix4776 := by decide +kernel

private theorem ok_root_9_11_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l suffix4776 = some suffix4777 := by decide +kernel

private theorem ok_root_9_11_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.l T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r suffix4777 = some suffix4778 := by decide +kernel

private theorem ok_root_9_11_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.l suffix4778 = some suffix4811 := by decide +kernel

private theorem ok_root_9_11_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_11.r.l T5_4.r.r suffix4811 = some suffix4844 := by decide +kernel

private theorem ok_root_9_11_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.l suffix4844 = some suffix4877 := by decide +kernel

private theorem ok_root_9_11_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.l T4_11.r.r T5_4.r.r suffix4877 = some suffix4910 := by decide +kernel

private theorem ok_root_9_11_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.l suffix4910 = some suffix4911 := by decide +kernel

private theorem ok_root_9_11_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_11.r.l T5_4.r.r suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_9_11_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.l suffix4912 = some suffix4943 := by decide +kernel

private theorem ok_root_9_11_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.l T3_9.l.r T4_11.r.r T5_4.r.r suffix4943 = some suffix4976 := by decide +kernel

private theorem ok_root_9_11_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.l suffix4976 = some suffix4977 := by decide +kernel

private theorem ok_root_9_11_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_11.r.l T5_4.r.r suffix4977 = some suffix4978 := by decide +kernel

private theorem ok_root_9_11_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.l suffix4978 = some suffix5010 := by decide +kernel

private theorem ok_root_9_11_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.l T4_11.r.r T5_4.r.r suffix5010 = some suffix5043 := by decide +kernel

private theorem ok_root_9_11_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.l suffix5043 = some suffix5044 := by decide +kernel

private theorem ok_root_9_11_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_11.r.l T5_4.r.r suffix5044 = some suffix5045 := by decide +kernel

private theorem ok_root_9_11_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.l.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.l suffix5045 = some suffix5046 := by decide +kernel

private theorem ok_root_9_11_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_4.r.r.v) T1_8.r.r T2_8.l.r T3_9.l.r T4_11.r.r T5_4.r.r suffix5046 = some suffix5079 := by decide +kernel

private theorem ok_root_9_11_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.l T4_11.r T5_4.r suffix4729 = some suffix5079 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_8.l T3_9.l T4_11.r T5_4.r suffix4730 = some suffix5079
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4731)
            · exact ok_root_9_11_4_b19_b0
            · exact ok_root_9_11_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4733)
            · exact ok_root_9_11_4_b19_b2
            · exact ok_root_9_11_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_9_11_4_b19_b4
            · exact ok_root_9_11_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_9_11_4_b19_b6
            · exact ok_root_9_11_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_9_11_4_b19_b8
            · exact ok_root_9_11_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4773)
            · exact ok_root_9_11_4_b19_b10
            · exact ok_root_9_11_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
            · exact ok_root_9_11_4_b19_b12
            · exact ok_root_9_11_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
            · exact ok_root_9_11_4_b19_b14
            · exact ok_root_9_11_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
            · exact ok_root_9_11_4_b19_b16
            · exact ok_root_9_11_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4877)
            · exact ok_root_9_11_4_b19_b18
            · exact ok_root_9_11_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
            · exact ok_root_9_11_4_b19_b20
            · exact ok_root_9_11_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
            · exact ok_root_9_11_4_b19_b22
            · exact ok_root_9_11_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4977)
            · exact ok_root_9_11_4_b19_b24
            · exact ok_root_9_11_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
            · exact ok_root_9_11_4_b19_b26
            · exact ok_root_9_11_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
            · exact ok_root_9_11_4_b19_b28
            · exact ok_root_9_11_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_9_11_4_b19_b30
            · exact ok_root_9_11_4_b19_b31

private theorem ok_root_9_11_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_11.l T5_4.l suffix5079 = some suffix5079 := by decide +kernel

private theorem ok_root_9_11_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_11.l T5_4.r suffix5079 = some suffix5080 := by decide +kernel

private theorem ok_root_9_11_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.l T3_9.r T4_11.r T5_4.l suffix5080 = some suffix5081 := by decide +kernel

private theorem ok_root_9_11_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.l.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.l T3_9.r T4_11.r T5_4.r suffix5081 = some suffix5093 := by decide +kernel

private theorem ok_root_9_11_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_11.l T5_4.l suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_9_11_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_11.l T5_4.r suffix5094 = some suffix5095 := by decide +kernel

private theorem ok_root_9_11_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.l T4_11.r T5_4.l suffix5095 = some suffix5096 := by decide +kernel

private theorem ok_root_9_11_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.l.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.l T4_11.r T5_4.r suffix5096 = some suffix5108 := by decide +kernel

private theorem ok_root_9_11_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_11.l T5_4.l suffix5108 = some suffix5108 := by decide +kernel

private theorem ok_root_9_11_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.l.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_11.l T5_4.r suffix5108 = some suffix5108 := by decide +kernel

private theorem ok_root_9_11_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.l.v) T1_8.r T2_8.r T3_9.r T4_11.r T5_4.l suffix5108 = some suffix5109 := by decide +kernel

private theorem ok_root_9_11_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_8.r.v).add T3_9.r.v).add T4_11.r.v).add T5_4.r.v) T1_8.r T2_8.r T3_9.r T4_11.r T5_4.r suffix5109 = some suffix5110 := by decide +kernel

private theorem ok_root_9_11_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_8.v).add T3_9.v).add T4_11.v).add T5_4.v) T1_8 T2_8 T3_9 T4_11 T5_4 suffix4681 = some suffix5110 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_8 T3_9 T4_11 T5_4 suffix4682 = some suffix5110
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4683)
            · exact ok_root_9_11_4_b0
            · exact ok_root_9_11_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4685)
            · exact ok_root_9_11_4_b2
            · exact ok_root_9_11_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
            · exact ok_root_9_11_4_b4
            · exact ok_root_9_11_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
            · exact ok_root_9_11_4_b6
            · exact ok_root_9_11_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_9_11_4_b8
            · exact ok_root_9_11_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_9_11_4_b10
            · exact ok_root_9_11_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
            · exact ok_root_9_11_4_b12
            · exact ok_root_9_11_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
            · exact ok_root_9_11_4_b14
            · exact ok_root_9_11_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4699)
            · exact ok_root_9_11_4_b16
            · exact ok_root_9_11_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
            · exact ok_root_9_11_4_b18
            · exact ok_root_9_11_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_9_11_4_b20
            · exact ok_root_9_11_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_9_11_4_b22
            · exact ok_root_9_11_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
            · exact ok_root_9_11_4_b24
            · exact ok_root_9_11_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
            · exact ok_root_9_11_4_b26
            · exact ok_root_9_11_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
            · exact ok_root_9_11_4_b28
            · exact ok_root_9_11_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
            · exact ok_root_9_11_4_b30
            · exact ok_root_9_11_4_b31

private theorem ok_root_9_11_5 : run_root_9_11 T5_5 suffix5110 = some suffix5261 := by decide +kernel

private theorem ok_root_9_11_6 : run_root_9_11 T5_6 suffix5261 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11_7 : run_root_9_11 T5_7 suffix5262 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11_8 : run_root_9_11 T5_8 suffix5262 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11_9 : run_root_9_11 T5_9 suffix5262 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11_10 : run_root_9_11 T5_10 suffix5262 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11_11 : run_root_9_11 T5_11 suffix5262 = some suffix5262 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4679 = some suffix5262 := by
  have h12 : allH [] run_root_9_11 suffix5262 = some suffix5262 := rfl
  have h11 := prepend (f := run_root_9_11) ok_root_9_11_11 h12
  have h10 := prepend (f := run_root_9_11) ok_root_9_11_10 h11
  have h9 := prepend (f := run_root_9_11) ok_root_9_11_9 h10
  have h8 := prepend (f := run_root_9_11) ok_root_9_11_8 h9
  have h7 := prepend (f := run_root_9_11) ok_root_9_11_7 h8
  have h6 := prepend (f := run_root_9_11) ok_root_9_11_6 h7
  have h5 := prepend (f := run_root_9_11) ok_root_9_11_5 h6
  have h4 := prepend (f := run_root_9_11) ok_root_9_11_4 h5
  have h3 := prepend (f := run_root_9_11) ok_root_9_11_3 h4
  have h2 := prepend (f := run_root_9_11) ok_root_9_11_2 h3
  have h1 := prepend (f := run_root_9_11) ok_root_9_11_1 h2
  have h0 := prepend (f := run_root_9_11) ok_root_9_11_0 h1
  exact h0

private theorem ok_root_9 : run_root T3_9 suffix1660 = some suffix5262 := by
  have h12 : allH [] run_root_9 suffix5262 = some suffix5262 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5262 = some suffix5323 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5323 = some suffix5345 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_8.v) T1_8 T2_8 L3 L4 L5 suffix0 = some suffix5345 := by
  have h12 : allH [] run_root suffix5345 = some suffix5345 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_8 L3 L4 L5 hs_8_8 = true := by
  rw [Replay08_08.original]
  exact Replay08_08.checked
#print axioms sub2_8_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
