import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_9.v).add v.v) T1_8 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix205 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_9.v).add T3_2.v).add v.v) T1_8 T2_9 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix205 = some suffix278 := by decide +kernel

private noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_8 T2_9 T3_2 T4_1 v

private theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix278 = some suffix278 := by decide +kernel

private theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix278 = some suffix278 := by decide +kernel

private theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix278 = some suffix278 := by decide +kernel

private theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix278 = some suffix278 := by decide +kernel

private theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix278 = some suffix278 := by decide +kernel

private theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix278 = some suffix279 := by decide +kernel

private theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix279 = some suffix280 := by decide +kernel

private theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix280 = some suffix357 := by decide +kernel

private theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.l suffix358 = some suffix361 := by decide +kernel

private theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.l T5_8.r suffix361 = some suffix362 := by decide +kernel

private theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.l suffix362 = some suffix362 := by decide +kernel

private theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.l T4_1.r T5_8.r suffix362 = some suffix362 := by decide +kernel

private theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.l suffix362 = some suffix363 := by decide +kernel

private theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.l T5_8.r suffix363 = some suffix363 := by decide +kernel

private theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.l suffix363 = some suffix363 := by decide +kernel

private theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.l T3_2.r T4_1.r T5_8.r suffix363 = some suffix363 := by decide +kernel

private theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.l suffix363 = some suffix380 := by decide +kernel

private theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.l T5_8.r suffix380 = some suffix385 := by decide +kernel

private theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.l suffix385 = some suffix386 := by decide +kernel

private theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.l T4_1.r T5_8.r suffix386 = some suffix387 := by decide +kernel

private theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.l suffix387 = some suffix394 := by decide +kernel

private theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.l T5_8.r suffix394 = some suffix397 := by decide +kernel

private theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.l suffix397 = some suffix398 := by decide +kernel

private theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_9.r T3_2.r T4_1.r T5_8.r suffix398 = some suffix399 := by decide +kernel

private theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.l suffix399 = some suffix416 := by decide +kernel

private theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.l T5_8.r suffix416 = some suffix417 := by decide +kernel

private theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.l suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.l T4_1.r T5_8.r suffix418 = some suffix419 := by decide +kernel

private theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.l suffix419 = some suffix420 := by decide +kernel

private theorem ok_root_2_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.l T5_8.r suffix420 = some suffix421 := by decide +kernel

private theorem ok_root_2_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.l suffix421 = some suffix422 := by decide +kernel

private theorem ok_root_2_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.l T3_2.r T4_1.r T5_8.r suffix422 = some suffix423 := by decide +kernel

private theorem ok_root_2_1_8_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l suffix424 = some suffix425 := by decide +kernel

private theorem ok_root_2_1_8_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r suffix425 = some suffix426 := by decide +kernel

private theorem ok_root_2_1_8_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l suffix426 = some suffix446 := by decide +kernel

private theorem ok_root_2_1_8_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r suffix446 = some suffix454 := by decide +kernel

private theorem ok_root_2_1_8_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l suffix454 = some suffix478 := by decide +kernel

private theorem ok_root_2_1_8_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r suffix478 = some suffix497 := by decide +kernel

private theorem ok_root_2_1_8_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l suffix497 = some suffix521 := by decide +kernel

private theorem ok_root_2_1_8_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r suffix521 = some suffix542 := by decide +kernel

private theorem ok_root_2_1_8_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_2_1_8_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r suffix543 = some suffix572 := by decide +kernel

private theorem ok_root_2_1_8_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l suffix572 = some suffix596 := by decide +kernel

private theorem ok_root_2_1_8_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r suffix596 = some suffix618 := by decide +kernel

private theorem ok_root_2_1_8_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l suffix618 = some suffix651 := by decide +kernel

private theorem ok_root_2_1_8_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r suffix651 = some suffix684 := by decide +kernel

private theorem ok_root_2_1_8_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l suffix684 = some suffix714 := by decide +kernel

private theorem ok_root_2_1_8_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r suffix714 = some suffix746 := by decide +kernel

private theorem ok_root_2_1_8_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.l suffix746 = some suffix757 := by decide +kernel

private theorem ok_root_2_1_8_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.l T5_8.l.r suffix757 = some suffix758 := by decide +kernel

private theorem ok_root_2_1_8_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.l suffix758 = some suffix759 := by decide +kernel

private theorem ok_root_2_1_8_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.l T4_1.l.r T5_8.l.r suffix759 = some suffix760 := by decide +kernel

private theorem ok_root_2_1_8_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.l suffix760 = some suffix782 := by decide +kernel

private theorem ok_root_2_1_8_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.l T5_8.l.r suffix782 = some suffix802 := by decide +kernel

private theorem ok_root_2_1_8_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.l suffix802 = some suffix835 := by decide +kernel

private theorem ok_root_2_1_8_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.l.r T4_1.l.r T5_8.l.r suffix835 = some suffix868 := by decide +kernel

private theorem ok_root_2_1_8_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.l suffix868 = some suffix881 := by decide +kernel

private theorem ok_root_2_1_8_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.l T5_8.l.r suffix881 = some suffix901 := by decide +kernel

private theorem ok_root_2_1_8_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.l suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_2_1_8_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.l T4_1.l.r T5_8.l.r suffix902 = some suffix935 := by decide +kernel

private theorem ok_root_2_1_8_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.l suffix935 = some suffix967 := by decide +kernel

private theorem ok_root_2_1_8_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.l T5_8.l.r suffix967 = some suffix1000 := by decide +kernel

private theorem ok_root_2_1_8_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.l suffix1000 = some suffix1033 := by decide +kernel

private theorem ok_root_2_1_8_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.l.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.l.r T4_1.l.r T5_8.l.r suffix1033 = some suffix1066 := by decide +kernel

private theorem ok_root_2_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.l suffix423 = some suffix1066 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.l suffix424 = some suffix1066
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
            · exact ok_root_2_1_8_b24_b0
            · exact ok_root_2_1_8_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_1_8_b24_b2
            · exact ok_root_2_1_8_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_1_8_b24_b4
            · exact ok_root_2_1_8_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
            · exact ok_root_2_1_8_b24_b6
            · exact ok_root_2_1_8_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_2_1_8_b24_b8
            · exact ok_root_2_1_8_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_2_1_8_b24_b10
            · exact ok_root_2_1_8_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_2_1_8_b24_b12
            · exact ok_root_2_1_8_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_2_1_8_b24_b14
            · exact ok_root_2_1_8_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
            · exact ok_root_2_1_8_b24_b16
            · exact ok_root_2_1_8_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_1_8_b24_b18
            · exact ok_root_2_1_8_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_2_1_8_b24_b20
            · exact ok_root_2_1_8_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_2_1_8_b24_b22
            · exact ok_root_2_1_8_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_2_1_8_b24_b24
            · exact ok_root_2_1_8_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_2_1_8_b24_b26
            · exact ok_root_2_1_8_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_2_1_8_b24_b28
            · exact ok_root_2_1_8_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_2_1_8_b24_b30
            · exact ok_root_2_1_8_b24_b31

private theorem ok_root_2_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.l T4_1.l T5_8.r suffix1066 = some suffix1180 := by decide +kernel

private theorem ok_root_2_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.l T4_1.r T5_8.l suffix1180 = some suffix1326 := by decide +kernel

private theorem ok_root_2_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.l T4_1.r T5_8.r suffix1326 = some suffix1362 := by decide +kernel

private theorem ok_root_2_1_8_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix1363 = some suffix1369 := by decide +kernel

private theorem ok_root_2_1_8_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_2_1_8_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix1370 = some suffix1371 := by decide +kernel

private theorem ok_root_2_1_8_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix1371 = some suffix1372 := by decide +kernel

private theorem ok_root_2_1_8_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix1372 = some suffix1373 := by decide +kernel

private theorem ok_root_2_1_8_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix1373 = some suffix1374 := by decide +kernel

private theorem ok_root_2_1_8_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix1374 = some suffix1375 := by decide +kernel

private theorem ok_root_2_1_8_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix1375 = some suffix1376 := by decide +kernel

private theorem ok_root_2_1_8_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix1376 = some suffix1396 := by decide +kernel

private theorem ok_root_2_1_8_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix1396 = some suffix1427 := by decide +kernel

private theorem ok_root_2_1_8_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix1427 = some suffix1449 := by decide +kernel

private theorem ok_root_2_1_8_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix1449 = some suffix1482 := by decide +kernel

private theorem ok_root_2_1_8_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_2_1_8_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix1483 = some suffix1491 := by decide +kernel

private theorem ok_root_2_1_8_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix1491 = some suffix1492 := by decide +kernel

private theorem ok_root_2_1_8_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix1492 = some suffix1493 := by decide +kernel

private theorem ok_root_2_1_8_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix1493 = some suffix1506 := by decide +kernel

private theorem ok_root_2_1_8_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix1506 = some suffix1520 := by decide +kernel

private theorem ok_root_2_1_8_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix1520 = some suffix1549 := by decide +kernel

private theorem ok_root_2_1_8_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix1549 = some suffix1579 := by decide +kernel

private theorem ok_root_2_1_8_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix1579 = some suffix1580 := by decide +kernel

private theorem ok_root_2_1_8_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix1580 = some suffix1581 := by decide +kernel

private theorem ok_root_2_1_8_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix1581 = some suffix1588 := by decide +kernel

private theorem ok_root_2_1_8_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix1588 = some suffix1589 := by decide +kernel

private theorem ok_root_2_1_8_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix1589 = some suffix1618 := by decide +kernel

private theorem ok_root_2_1_8_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix1618 = some suffix1651 := by decide +kernel

private theorem ok_root_2_1_8_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix1651 = some suffix1684 := by decide +kernel

private theorem ok_root_2_1_8_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix1684 = some suffix1717 := by decide +kernel

private theorem ok_root_2_1_8_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix1717 = some suffix1724 := by decide +kernel

private theorem ok_root_2_1_8_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix1724 = some suffix1748 := by decide +kernel

private theorem ok_root_2_1_8_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix1748 = some suffix1773 := by decide +kernel

private theorem ok_root_2_1_8_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix1773 = some suffix1806 := by decide +kernel

private theorem ok_root_2_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.r T4_1.l T5_8.l suffix1362 = some suffix1806 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_2.r T4_1.l T5_8.l suffix1363 = some suffix1806
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1493)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_2_1_8_b28_b0
            · exact ok_root_2_1_8_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_2_1_8_b28_b2
            · exact ok_root_2_1_8_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_2_1_8_b28_b4
            · exact ok_root_2_1_8_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
            · exact ok_root_2_1_8_b28_b6
            · exact ok_root_2_1_8_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
            · exact ok_root_2_1_8_b28_b8
            · exact ok_root_2_1_8_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_2_1_8_b28_b10
            · exact ok_root_2_1_8_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_2_1_8_b28_b12
            · exact ok_root_2_1_8_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
            · exact ok_root_2_1_8_b28_b14
            · exact ok_root_2_1_8_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1506)
            · exact ok_root_2_1_8_b28_b16
            · exact ok_root_2_1_8_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1549)
            · exact ok_root_2_1_8_b28_b18
            · exact ok_root_2_1_8_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1580)
            · exact ok_root_2_1_8_b28_b20
            · exact ok_root_2_1_8_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_2_1_8_b28_b22
            · exact ok_root_2_1_8_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_2_1_8_b28_b24
            · exact ok_root_2_1_8_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_2_1_8_b28_b26
            · exact ok_root_2_1_8_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1724)
            · exact ok_root_2_1_8_b28_b28
            · exact ok_root_2_1_8_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_2_1_8_b28_b30
            · exact ok_root_2_1_8_b28_b31

private theorem ok_root_2_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.r T4_1.l T5_8.r suffix1806 = some suffix1949 := by decide +kernel

private theorem ok_root_2_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_9.r T3_2.r T4_1.r T5_8.l suffix1949 = some suffix2114 := by decide +kernel

private theorem ok_root_2_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_9.r T3_2.r T4_1.r T5_8.r suffix2114 = some suffix2195 := by decide +kernel

private theorem ok_root_2_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_2.v).add T4_1.v).add T5_8.v) T1_8 T2_9 T3_2 T4_1 T5_8 suffix357 = some suffix2195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_9 T3_2 T4_1 T5_8 suffix358 = some suffix2195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix399)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix361)
            · exact ok_root_2_1_8_b0
            · exact ok_root_2_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
            · exact ok_root_2_1_8_b2
            · exact ok_root_2_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
            · exact ok_root_2_1_8_b4
            · exact ok_root_2_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix363)
            · exact ok_root_2_1_8_b6
            · exact ok_root_2_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_2_1_8_b8
            · exact ok_root_2_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
            · exact ok_root_2_1_8_b10
            · exact ok_root_2_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix394)
            · exact ok_root_2_1_8_b12
            · exact ok_root_2_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix398)
            · exact ok_root_2_1_8_b14
            · exact ok_root_2_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_2_1_8_b16
            · exact ok_root_2_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_2_1_8_b18
            · exact ok_root_2_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
            · exact ok_root_2_1_8_b20
            · exact ok_root_2_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_2_1_8_b22
            · exact ok_root_2_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_2_1_8_b24
            · exact ok_root_2_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
            · exact ok_root_2_1_8_b26
            · exact ok_root_2_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_2_1_8_b28
            · exact ok_root_2_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_1_8_b30
            · exact ok_root_2_1_8_b31

private theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix2195 = some suffix2199 := by decide +kernel

private theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix2199 = some suffix2199 := by decide +kernel

private theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix2199 = some suffix2199 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix278 = some suffix2199 := by
  have h12 : allH [] run_root_2_1 suffix2199 = some suffix2199 := rfl
  have h11 := prepend (f := run_root_2_1) ok_root_2_1_11 h12
  have h10 := prepend (f := run_root_2_1) ok_root_2_1_10 h11
  have h9 := prepend (f := run_root_2_1) ok_root_2_1_9 h10
  have h8 := prepend (f := run_root_2_1) ok_root_2_1_8 h9
  have h7 := prepend (f := run_root_2_1) ok_root_2_1_7 h8
  have h6 := prepend (f := run_root_2_1) ok_root_2_1_6 h7
  have h5 := prepend (f := run_root_2_1) ok_root_2_1_5 h6
  have h4 := prepend (f := run_root_2_1) ok_root_2_1_4 h5
  have h3 := prepend (f := run_root_2_1) ok_root_2_1_3 h4
  have h2 := prepend (f := run_root_2_1) ok_root_2_1_2 h3
  have h1 := prepend (f := run_root_2_1) ok_root_2_1_1 h2
  have h0 := prepend (f := run_root_2_1) ok_root_2_1_0 h1
  exact h0

private theorem ok_root_2_2 : run_root_2 T4_2 suffix2199 = some suffix2204 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix2204 = some suffix2204 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2204 = some suffix2204 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2204 = some suffix2204 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2204 = some suffix2206 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2206 = some suffix2208 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2208 = some suffix2208 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2208 = some suffix2211 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2211 = some suffix2238 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2238 = some suffix2258 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix205 = some suffix2258 := by
  have h12 : allH [] run_root_2 suffix2258 = some suffix2258 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_9.v).add T3_3.v).add v.v) T1_8 T2_9 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2258 = some suffix2261 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix2261 = some suffix2344 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2344 = some suffix2346 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix2346 = some suffix2350 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2350 = some suffix2482 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2482 = some suffix2627 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2627 = some suffix2629 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2629 = some suffix2629 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2629 = some suffix2631 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2631 = some suffix2633 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2258 = some suffix2633 := by
  have h12 : allH [] run_root_3 suffix2633 = some suffix2633 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add v.v) T1_8 T2_9 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2633 = some suffix2633 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2633 = some suffix2633 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2634 = some suffix2636 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2636 = some suffix2638 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2638 = some suffix2642 := by decide +kernel

private noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_6.v).add v.v) T1_8 T2_9 T3_4 T4_6 v

private theorem ok_root_4_6_0 : run_root_4_6 T5_0 suffix2642 = some suffix2642 := by decide +kernel

private theorem ok_root_4_6_1 : run_root_4_6 T5_1 suffix2642 = some suffix2642 := by decide +kernel

private theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix2642 = some suffix2642 := by decide +kernel

private theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix2642 = some suffix2642 := by decide +kernel

private theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix2642 = some suffix2642 := by decide +kernel

private theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix2642 = some suffix2698 := by decide +kernel

private theorem ok_root_4_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.l suffix2699 = some suffix2715 := by decide +kernel

private theorem ok_root_4_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.l T5_6.r suffix2715 = some suffix2720 := by decide +kernel

private theorem ok_root_4_6_6_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix2721 = some suffix2722 := by decide +kernel

private theorem ok_root_4_6_6_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix2722 = some suffix2723 := by decide +kernel

private theorem ok_root_4_6_6_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_4_6_6_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_4_6_6_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_4_6_6_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_4_6_6_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_4_6_6_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix2728 = some suffix2729 := by decide +kernel

private theorem ok_root_4_6_6_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix2729 = some suffix2730 := by decide +kernel

private theorem ok_root_4_6_6_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix2730 = some suffix2735 := by decide +kernel

private theorem ok_root_4_6_6_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix2735 = some suffix2736 := by decide +kernel

private theorem ok_root_4_6_6_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix2736 = some suffix2737 := by decide +kernel

private theorem ok_root_4_6_6_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix2737 = some suffix2738 := by decide +kernel

private theorem ok_root_4_6_6_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix2738 = some suffix2739 := by decide +kernel

private theorem ok_root_4_6_6_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix2739 = some suffix2740 := by decide +kernel

private theorem ok_root_4_6_6_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_4_6_6_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_4_6_6_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_4_6_6_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_4_6_6_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_4_6_6_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix2777 = some suffix2778 := by decide +kernel

private theorem ok_root_4_6_6_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix2778 = some suffix2779 := by decide +kernel

private theorem ok_root_4_6_6_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix2779 = some suffix2790 := by decide +kernel

private theorem ok_root_4_6_6_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix2790 = some suffix2815 := by decide +kernel

private theorem ok_root_4_6_6_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix2815 = some suffix2816 := by decide +kernel

private theorem ok_root_4_6_6_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix2816 = some suffix2845 := by decide +kernel

private theorem ok_root_4_6_6_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix2845 = some suffix2878 := by decide +kernel

private theorem ok_root_4_6_6_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix2878 = some suffix2911 := by decide +kernel

private theorem ok_root_4_6_6_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix2911 = some suffix2912 := by decide +kernel

private theorem ok_root_4_6_6_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix2912 = some suffix2936 := by decide +kernel

private theorem ok_root_4_6_6_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix2936 = some suffix2964 := by decide +kernel

private theorem ok_root_4_6_6_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.l.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix2964 = some suffix2997 := by decide +kernel

private theorem ok_root_4_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.l suffix2720 = some suffix2997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.l suffix2721 = some suffix2997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_4_6_6_b2_b0
            · exact ok_root_4_6_6_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_4_6_6_b2_b2
            · exact ok_root_4_6_6_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_4_6_6_b2_b4
            · exact ok_root_4_6_6_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_4_6_6_b2_b6
            · exact ok_root_4_6_6_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_6_6_b2_b8
            · exact ok_root_4_6_6_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
            · exact ok_root_4_6_6_b2_b10
            · exact ok_root_4_6_6_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_4_6_6_b2_b12
            · exact ok_root_4_6_6_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_4_6_6_b2_b14
            · exact ok_root_4_6_6_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_4_6_6_b2_b16
            · exact ok_root_4_6_6_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_4_6_6_b2_b18
            · exact ok_root_4_6_6_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
            · exact ok_root_4_6_6_b2_b20
            · exact ok_root_4_6_6_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_4_6_6_b2_b22
            · exact ok_root_4_6_6_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2816)
            · exact ok_root_4_6_6_b2_b24
            · exact ok_root_4_6_6_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_4_6_6_b2_b26
            · exact ok_root_4_6_6_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_4_6_6_b2_b28
            · exact ok_root_4_6_6_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_4_6_6_b2_b30
            · exact ok_root_4_6_6_b2_b31

private theorem ok_root_4_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_6.r T5_6.r suffix2997 = some suffix3142 := by decide +kernel

private theorem ok_root_4_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.l suffix3142 = some suffix3143 := by decide +kernel

private theorem ok_root_4_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.l T5_6.r suffix3143 = some suffix3144 := by decide +kernel

private theorem ok_root_4_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.l suffix3144 = some suffix3153 := by decide +kernel

private theorem ok_root_4_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_6.r T5_6.r suffix3153 = some suffix3160 := by decide +kernel

private theorem ok_root_4_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.l suffix3160 = some suffix3161 := by decide +kernel

private theorem ok_root_4_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.l T5_6.r suffix3161 = some suffix3162 := by decide +kernel

private theorem ok_root_4_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.l suffix3162 = some suffix3329 := by decide +kernel

private theorem ok_root_4_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_6.r T5_6.r suffix3329 = some suffix3375 := by decide +kernel

private theorem ok_root_4_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.l suffix3375 = some suffix3376 := by decide +kernel

private theorem ok_root_4_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.l T5_6.r suffix3376 = some suffix3376 := by decide +kernel

private theorem ok_root_4_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.l suffix3376 = some suffix3383 := by decide +kernel

private theorem ok_root_4_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_6.r T5_6.r suffix3383 = some suffix3388 := by decide +kernel

private theorem ok_root_4_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.l suffix3388 = some suffix3395 := by decide +kernel

private theorem ok_root_4_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_6.l T5_6.r suffix3395 = some suffix3396 := by decide +kernel

private theorem ok_root_4_6_6_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix3397 = some suffix3398 := by decide +kernel

private theorem ok_root_4_6_6_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix3398 = some suffix3399 := by decide +kernel

private theorem ok_root_4_6_6_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix3399 = some suffix3428 := by decide +kernel

private theorem ok_root_4_6_6_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix3428 = some suffix3461 := by decide +kernel

private theorem ok_root_4_6_6_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix3461 = some suffix3462 := by decide +kernel

private theorem ok_root_4_6_6_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix3462 = some suffix3475 := by decide +kernel

private theorem ok_root_4_6_6_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix3475 = some suffix3489 := by decide +kernel

private theorem ok_root_4_6_6_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix3489 = some suffix3521 := by decide +kernel

private theorem ok_root_4_6_6_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix3521 = some suffix3522 := by decide +kernel

private theorem ok_root_4_6_6_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix3522 = some suffix3523 := by decide +kernel

private theorem ok_root_4_6_6_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix3523 = some suffix3556 := by decide +kernel

private theorem ok_root_4_6_6_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix3556 = some suffix3589 := by decide +kernel

private theorem ok_root_4_6_6_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix3589 = some suffix3592 := by decide +kernel

private theorem ok_root_4_6_6_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix3592 = some suffix3612 := by decide +kernel

private theorem ok_root_4_6_6_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix3612 = some suffix3635 := by decide +kernel

private theorem ok_root_4_6_6_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix3635 = some suffix3668 := by decide +kernel

private theorem ok_root_4_6_6_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.l suffix3668 = some suffix3669 := by decide +kernel

private theorem ok_root_4_6_6_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.l.r suffix3669 = some suffix3670 := by decide +kernel

private theorem ok_root_4_6_6_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.l suffix3670 = some suffix3671 := by decide +kernel

private theorem ok_root_4_6_6_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.l.r suffix3671 = some suffix3672 := by decide +kernel

private theorem ok_root_4_6_6_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.l suffix3672 = some suffix3672 := by decide +kernel

private theorem ok_root_4_6_6_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.l.r suffix3672 = some suffix3673 := by decide +kernel

private theorem ok_root_4_6_6_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.l suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_4_6_6_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.l.r suffix3674 = some suffix3690 := by decide +kernel

private theorem ok_root_4_6_6_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.l suffix3690 = some suffix3691 := by decide +kernel

private theorem ok_root_4_6_6_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.l.r suffix3691 = some suffix3692 := by decide +kernel

private theorem ok_root_4_6_6_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.l suffix3692 = some suffix3693 := by decide +kernel

private theorem ok_root_4_6_6_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.l.r suffix3693 = some suffix3694 := by decide +kernel

private theorem ok_root_4_6_6_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.l suffix3694 = some suffix3694 := by decide +kernel

private theorem ok_root_4_6_6_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.l.r suffix3694 = some suffix3695 := by decide +kernel

private theorem ok_root_4_6_6_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.l suffix3695 = some suffix3699 := by decide +kernel

private theorem ok_root_4_6_6_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.l.r suffix3699 = some suffix3726 := by decide +kernel

private theorem ok_root_4_6_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_6.r T5_6.l suffix3396 = some suffix3726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.l T3_4.l T4_6.r T5_6.l suffix3397 = some suffix3726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3521)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3398)
            · exact ok_root_4_6_6_b18_b0
            · exact ok_root_4_6_6_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3428)
            · exact ok_root_4_6_6_b18_b2
            · exact ok_root_4_6_6_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3462)
            · exact ok_root_4_6_6_b18_b4
            · exact ok_root_4_6_6_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_4_6_6_b18_b6
            · exact ok_root_4_6_6_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3589)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
            · exact ok_root_4_6_6_b18_b8
            · exact ok_root_4_6_6_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
            · exact ok_root_4_6_6_b18_b10
            · exact ok_root_4_6_6_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3592)
            · exact ok_root_4_6_6_b18_b12
            · exact ok_root_4_6_6_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
            · exact ok_root_4_6_6_b18_b14
            · exact ok_root_4_6_6_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3690)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_4_6_6_b18_b16
            · exact ok_root_4_6_6_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_4_6_6_b18_b18
            · exact ok_root_4_6_6_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
            · exact ok_root_4_6_6_b18_b20
            · exact ok_root_4_6_6_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_4_6_6_b18_b22
            · exact ok_root_4_6_6_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3691)
            · exact ok_root_4_6_6_b18_b24
            · exact ok_root_4_6_6_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
            · exact ok_root_4_6_6_b18_b26
            · exact ok_root_4_6_6_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_4_6_6_b18_b28
            · exact ok_root_4_6_6_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3699)
            · exact ok_root_4_6_6_b18_b30
            · exact ok_root_4_6_6_b18_b31

private theorem ok_root_4_6_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.r.l suffix3727 = some suffix3728 := by decide +kernel

private theorem ok_root_4_6_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.l T5_6.r.r suffix3728 = some suffix3729 := by decide +kernel

private theorem ok_root_4_6_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.r.l suffix3729 = some suffix3762 := by decide +kernel

private theorem ok_root_4_6_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_6.r.r T5_6.r.r suffix3762 = some suffix3763 := by decide +kernel

private theorem ok_root_4_6_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.r.l suffix3763 = some suffix3764 := by decide +kernel

private theorem ok_root_4_6_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.l T5_6.r.r suffix3764 = some suffix3765 := by decide +kernel

private theorem ok_root_4_6_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.r.l suffix3765 = some suffix3798 := by decide +kernel

private theorem ok_root_4_6_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_6.r.r T5_6.r.r suffix3798 = some suffix3799 := by decide +kernel

private theorem ok_root_4_6_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.r.l suffix3799 = some suffix3814 := by decide +kernel

private theorem ok_root_4_6_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.l T5_6.r.r suffix3814 = some suffix3815 := by decide +kernel

private theorem ok_root_4_6_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.r.l suffix3815 = some suffix3848 := by decide +kernel

private theorem ok_root_4_6_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_6.r.r T5_6.r.r suffix3848 = some suffix3863 := by decide +kernel

private theorem ok_root_4_6_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.r.l suffix3863 = some suffix3864 := by decide +kernel

private theorem ok_root_4_6_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.l T5_6.r.r suffix3864 = some suffix3865 := by decide +kernel

private theorem ok_root_4_6_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.r.l suffix3865 = some suffix3898 := by decide +kernel

private theorem ok_root_4_6_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_6.r.r T5_6.r.r suffix3898 = some suffix3927 := by decide +kernel

private theorem ok_root_4_6_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.r.l suffix3927 = some suffix3928 := by decide +kernel

private theorem ok_root_4_6_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.l T5_6.r.r suffix3928 = some suffix3928 := by decide +kernel

private theorem ok_root_4_6_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.r.l suffix3928 = some suffix3929 := by decide +kernel

private theorem ok_root_4_6_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_6.r.r T5_6.r.r suffix3929 = some suffix3930 := by decide +kernel

private theorem ok_root_4_6_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.r.l suffix3930 = some suffix3931 := by decide +kernel

private theorem ok_root_4_6_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.l T5_6.r.r suffix3931 = some suffix3932 := by decide +kernel

private theorem ok_root_4_6_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.r.l suffix3932 = some suffix3954 := by decide +kernel

private theorem ok_root_4_6_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_6.r.r T5_6.r.r suffix3954 = some suffix3955 := by decide +kernel

private theorem ok_root_4_6_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.r.l suffix3955 = some suffix3956 := by decide +kernel

private theorem ok_root_4_6_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.l T5_6.r.r suffix3956 = some suffix3957 := by decide +kernel

private theorem ok_root_4_6_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.r.l suffix3957 = some suffix3958 := by decide +kernel

private theorem ok_root_4_6_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_6.r.r T5_6.r.r suffix3958 = some suffix3959 := by decide +kernel

private theorem ok_root_4_6_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.r.l suffix3959 = some suffix3960 := by decide +kernel

private theorem ok_root_4_6_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.l T5_6.r.r suffix3960 = some suffix3961 := by decide +kernel

private theorem ok_root_4_6_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.r.l suffix3961 = some suffix3994 := by decide +kernel

private theorem ok_root_4_6_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_6.r.r T5_6.r.r suffix3994 = some suffix4023 := by decide +kernel

private theorem ok_root_4_6_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_6.r T5_6.r suffix3726 = some suffix4023 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.l T3_4.l T4_6.r T5_6.r suffix3727 = some suffix4023
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
            · exact ok_root_4_6_6_b19_b0
            · exact ok_root_4_6_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_4_6_6_b19_b2
            · exact ok_root_4_6_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
            · exact ok_root_4_6_6_b19_b4
            · exact ok_root_4_6_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_4_6_6_b19_b6
            · exact ok_root_4_6_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
            · exact ok_root_4_6_6_b19_b8
            · exact ok_root_4_6_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3848)
            · exact ok_root_4_6_6_b19_b10
            · exact ok_root_4_6_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
            · exact ok_root_4_6_6_b19_b12
            · exact ok_root_4_6_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
            · exact ok_root_4_6_6_b19_b14
            · exact ok_root_4_6_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
            · exact ok_root_4_6_6_b19_b16
            · exact ok_root_4_6_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_4_6_6_b19_b18
            · exact ok_root_4_6_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_4_6_6_b19_b20
            · exact ok_root_4_6_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
            · exact ok_root_4_6_6_b19_b22
            · exact ok_root_4_6_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3956)
            · exact ok_root_4_6_6_b19_b24
            · exact ok_root_4_6_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
            · exact ok_root_4_6_6_b19_b26
            · exact ok_root_4_6_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_4_6_6_b19_b28
            · exact ok_root_4_6_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3994)
            · exact ok_root_4_6_6_b19_b30
            · exact ok_root_4_6_6_b19_b31

private theorem ok_root_4_6_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.r T4_6.l T5_6.l suffix4023 = some suffix4024 := by decide +kernel

private theorem ok_root_4_6_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.r T4_6.l T5_6.r suffix4024 = some suffix4025 := by decide +kernel

private theorem ok_root_4_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.r T4_6.r T5_6.l suffix4025 = some suffix4057 := by decide +kernel

private theorem ok_root_4_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.r T4_6.r T5_6.r suffix4057 = some suffix4142 := by decide +kernel

private theorem ok_root_4_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.l T4_6.l T5_6.l suffix4142 = some suffix4143 := by decide +kernel

private theorem ok_root_4_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.l T4_6.l T5_6.r suffix4143 = some suffix4144 := by decide +kernel

private theorem ok_root_4_6_6_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_6.r.l T5_6.l.l suffix4145 = some suffix4146 := by decide +kernel

private theorem ok_root_4_6_6_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_6.r.l T5_6.l.r suffix4146 = some suffix4147 := by decide +kernel

private theorem ok_root_4_6_6_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_6.r.r T5_6.l.l suffix4147 = some suffix4179 := by decide +kernel

private theorem ok_root_4_6_6_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_6.r.r T5_6.l.r suffix4179 = some suffix4212 := by decide +kernel

private theorem ok_root_4_6_6_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_6.r.l T5_6.l.l suffix4212 = some suffix4213 := by decide +kernel

private theorem ok_root_4_6_6_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_6.r.l T5_6.l.r suffix4213 = some suffix4229 := by decide +kernel

private theorem ok_root_4_6_6_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_6.r.r T5_6.l.l suffix4229 = some suffix4259 := by decide +kernel

private theorem ok_root_4_6_6_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_6.r.r T5_6.l.r suffix4259 = some suffix4292 := by decide +kernel

private theorem ok_root_4_6_6_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_6.r.l T5_6.l.l suffix4292 = some suffix4293 := by decide +kernel

private theorem ok_root_4_6_6_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_6.r.l T5_6.l.r suffix4293 = some suffix4294 := by decide +kernel

private theorem ok_root_4_6_6_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_6.r.r T5_6.l.l suffix4294 = some suffix4295 := by decide +kernel

private theorem ok_root_4_6_6_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_6.r.r T5_6.l.r suffix4295 = some suffix4319 := by decide +kernel

private theorem ok_root_4_6_6_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_6.r.l T5_6.l.l suffix4319 = some suffix4320 := by decide +kernel

private theorem ok_root_4_6_6_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_6.r.l T5_6.l.r suffix4320 = some suffix4321 := by decide +kernel

private theorem ok_root_4_6_6_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_6.r.r T5_6.l.l suffix4321 = some suffix4322 := by decide +kernel

private theorem ok_root_4_6_6_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_6.r.r T5_6.l.r suffix4322 = some suffix4347 := by decide +kernel

private theorem ok_root_4_6_6_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_6.r.l T5_6.l.l suffix4347 = some suffix4348 := by decide +kernel

private theorem ok_root_4_6_6_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_6.r.l T5_6.l.r suffix4348 = some suffix4349 := by decide +kernel

private theorem ok_root_4_6_6_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_6.r.r T5_6.l.l suffix4349 = some suffix4350 := by decide +kernel

private theorem ok_root_4_6_6_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_6.r.r T5_6.l.r suffix4350 = some suffix4381 := by decide +kernel

private theorem ok_root_4_6_6_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_6.r.l T5_6.l.l suffix4381 = some suffix4381 := by decide +kernel

private theorem ok_root_4_6_6_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_6.r.l T5_6.l.r suffix4381 = some suffix4382 := by decide +kernel

private theorem ok_root_4_6_6_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_6.r.r T5_6.l.l suffix4382 = some suffix4393 := by decide +kernel

private theorem ok_root_4_6_6_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_6.r.r T5_6.l.r suffix4393 = some suffix4424 := by decide +kernel

private theorem ok_root_4_6_6_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_6.r.l T5_6.l.l suffix4424 = some suffix4424 := by decide +kernel

private theorem ok_root_4_6_6_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_6.r.l T5_6.l.r suffix4424 = some suffix4424 := by decide +kernel

private theorem ok_root_4_6_6_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_6.r.r T5_6.l.l suffix4424 = some suffix4425 := by decide +kernel

private theorem ok_root_4_6_6_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_6.r.r T5_6.l.r suffix4425 = some suffix4426 := by decide +kernel

private theorem ok_root_4_6_6_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_6.r.l T5_6.l.l suffix4426 = some suffix4426 := by decide +kernel

private theorem ok_root_4_6_6_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_6.r.l T5_6.l.r suffix4426 = some suffix4426 := by decide +kernel

private theorem ok_root_4_6_6_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_6.r.r T5_6.l.l suffix4426 = some suffix4427 := by decide +kernel

private theorem ok_root_4_6_6_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_6.r.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_6.r.r T5_6.l.r suffix4427 = some suffix4447 := by decide +kernel

private theorem ok_root_4_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.l T4_6.r T5_6.l suffix4144 = some suffix4447 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.l T4_6.r T5_6.l suffix4145 = some suffix4447
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_4_6_6_b26_b0
            · exact ok_root_4_6_6_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
            · exact ok_root_4_6_6_b26_b2
            · exact ok_root_4_6_6_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4213)
            · exact ok_root_4_6_6_b26_b4
            · exact ok_root_4_6_6_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_4_6_6_b26_b6
            · exact ok_root_4_6_6_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
            · exact ok_root_4_6_6_b26_b8
            · exact ok_root_4_6_6_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
            · exact ok_root_4_6_6_b26_b10
            · exact ok_root_4_6_6_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
            · exact ok_root_4_6_6_b26_b12
            · exact ok_root_4_6_6_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4322)
            · exact ok_root_4_6_6_b26_b14
            · exact ok_root_4_6_6_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4348)
            · exact ok_root_4_6_6_b26_b16
            · exact ok_root_4_6_6_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_4_6_6_b26_b18
            · exact ok_root_4_6_6_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
            · exact ok_root_4_6_6_b26_b20
            · exact ok_root_4_6_6_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_4_6_6_b26_b22
            · exact ok_root_4_6_6_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
            · exact ok_root_4_6_6_b26_b24
            · exact ok_root_4_6_6_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4425)
            · exact ok_root_4_6_6_b26_b26
            · exact ok_root_4_6_6_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
            · exact ok_root_4_6_6_b26_b28
            · exact ok_root_4_6_6_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
            · exact ok_root_4_6_6_b26_b30
            · exact ok_root_4_6_6_b26_b31

private theorem ok_root_4_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.l T4_6.r T5_6.r suffix4447 = some suffix4693 := by decide +kernel

private theorem ok_root_4_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.r T4_6.l T5_6.l suffix4693 = some suffix4693 := by decide +kernel

private theorem ok_root_4_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.r T4_6.l T5_6.r suffix4693 = some suffix4694 := by decide +kernel

private theorem ok_root_4_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.r T4_6.r T5_6.l suffix4694 = some suffix4749 := by decide +kernel

private theorem ok_root_4_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.r T4_6.r T5_6.r suffix4749 = some suffix4862 := by decide +kernel

private theorem ok_root_4_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_6.v).add T5_6.v) T1_8 T2_9 T3_4 T4_6 T5_6 suffix2698 = some suffix4862 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_9 T3_4 T4_6 T5_6 suffix2699 = some suffix4862
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3142)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
            · exact ok_root_4_6_6_b0
            · exact ok_root_4_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
            · exact ok_root_4_6_6_b2
            · exact ok_root_4_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3143)
            · exact ok_root_4_6_6_b4
            · exact ok_root_4_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3153)
            · exact ok_root_4_6_6_b6
            · exact ok_root_4_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_4_6_6_b8
            · exact ok_root_4_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3329)
            · exact ok_root_4_6_6_b10
            · exact ok_root_4_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
            · exact ok_root_4_6_6_b12
            · exact ok_root_4_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
            · exact ok_root_4_6_6_b14
            · exact ok_root_4_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3395)
            · exact ok_root_4_6_6_b16
            · exact ok_root_4_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
            · exact ok_root_4_6_6_b18
            · exact ok_root_4_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_4_6_6_b20
            · exact ok_root_4_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_4_6_6_b22
            · exact ok_root_4_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4143)
            · exact ok_root_4_6_6_b24
            · exact ok_root_4_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4447)
            · exact ok_root_4_6_6_b26
            · exact ok_root_4_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
            · exact ok_root_4_6_6_b28
            · exact ok_root_4_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
            · exact ok_root_4_6_6_b30
            · exact ok_root_4_6_6_b31

private theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix4862 = some suffix4889 := by decide +kernel

private theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2642 = some suffix4889 := by
  have h12 : allH [] run_root_4_6 suffix4889 = some suffix4889 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

private noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_7.v).add v.v) T1_8 T2_9 T3_4 T4_7 v

private theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix4889 = some suffix4889 := by decide +kernel

private theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix4889 = some suffix4890 := by decide +kernel

private theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix4890 = some suffix4939 := by decide +kernel

private theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_6.l suffix4940 = some suffix5041 := by decide +kernel

private theorem ok_root_4_7_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_6.r suffix5041 = some suffix5143 := by decide +kernel

private theorem ok_root_4_7_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_6.l suffix5143 = some suffix5144 := by decide +kernel

private theorem ok_root_4_7_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_6.r suffix5144 = some suffix5145 := by decide +kernel

private theorem ok_root_4_7_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_6.l suffix5145 = some suffix5150 := by decide +kernel

private theorem ok_root_4_7_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_6.r suffix5150 = some suffix5160 := by decide +kernel

private theorem ok_root_4_7_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_6.l suffix5160 = some suffix5160 := by decide +kernel

private theorem ok_root_4_7_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_6.r suffix5160 = some suffix5161 := by decide +kernel

private theorem ok_root_4_7_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_6.l suffix5161 = some suffix5270 := by decide +kernel

private theorem ok_root_4_7_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_6.r suffix5270 = some suffix5349 := by decide +kernel

private theorem ok_root_4_7_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_6.l suffix5349 = some suffix5350 := by decide +kernel

private theorem ok_root_4_7_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_6.r suffix5350 = some suffix5351 := by decide +kernel

private theorem ok_root_4_7_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_6.l suffix5351 = some suffix5360 := by decide +kernel

private theorem ok_root_4_7_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_6.r suffix5360 = some suffix5370 := by decide +kernel

private theorem ok_root_4_7_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_6.l suffix5370 = some suffix5371 := by decide +kernel

private theorem ok_root_4_7_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_6.r suffix5371 = some suffix5372 := by decide +kernel

private theorem ok_root_4_7_6_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.l.l suffix5373 = some suffix5374 := by decide +kernel

private theorem ok_root_4_7_6_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.l.r suffix5374 = some suffix5407 := by decide +kernel

private theorem ok_root_4_7_6_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.l.l suffix5407 = some suffix5408 := by decide +kernel

private theorem ok_root_4_7_6_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.l.r suffix5408 = some suffix5409 := by decide +kernel

private theorem ok_root_4_7_6_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.l.l suffix5409 = some suffix5421 := by decide +kernel

private theorem ok_root_4_7_6_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.l.r suffix5421 = some suffix5451 := by decide +kernel

private theorem ok_root_4_7_6_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.l.l suffix5451 = some suffix5452 := by decide +kernel

private theorem ok_root_4_7_6_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.l.r suffix5452 = some suffix5463 := by decide +kernel

private theorem ok_root_4_7_6_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.l.l suffix5463 = some suffix5496 := by decide +kernel

private theorem ok_root_4_7_6_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.l.r suffix5496 = some suffix5529 := by decide +kernel

private theorem ok_root_4_7_6_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.l.l suffix5529 = some suffix5530 := by decide +kernel

private theorem ok_root_4_7_6_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.l.r suffix5530 = some suffix5563 := by decide +kernel

private theorem ok_root_4_7_6_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.l.l suffix5563 = some suffix5594 := by decide +kernel

private theorem ok_root_4_7_6_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.l.r suffix5594 = some suffix5627 := by decide +kernel

private theorem ok_root_4_7_6_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.l.l suffix5627 = some suffix5643 := by decide +kernel

private theorem ok_root_4_7_6_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.l.r suffix5643 = some suffix5673 := by decide +kernel

private theorem ok_root_4_7_6_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.l.l suffix5673 = some suffix5674 := by decide +kernel

private theorem ok_root_4_7_6_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.l.r suffix5674 = some suffix5703 := by decide +kernel

private theorem ok_root_4_7_6_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.l.l suffix5703 = some suffix5704 := by decide +kernel

private theorem ok_root_4_7_6_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.l.r suffix5704 = some suffix5705 := by decide +kernel

private theorem ok_root_4_7_6_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.l.l suffix5705 = some suffix5708 := by decide +kernel

private theorem ok_root_4_7_6_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.l.r suffix5708 = some suffix5734 := by decide +kernel

private theorem ok_root_4_7_6_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.l.l suffix5734 = some suffix5735 := by decide +kernel

private theorem ok_root_4_7_6_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.l.r suffix5735 = some suffix5753 := by decide +kernel

private theorem ok_root_4_7_6_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.l.l suffix5753 = some suffix5782 := by decide +kernel

private theorem ok_root_4_7_6_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.l.r suffix5782 = some suffix5815 := by decide +kernel

private theorem ok_root_4_7_6_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.l.l suffix5815 = some suffix5838 := by decide +kernel

private theorem ok_root_4_7_6_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.l.r suffix5838 = some suffix5871 := by decide +kernel

private theorem ok_root_4_7_6_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.l.l suffix5871 = some suffix5892 := by decide +kernel

private theorem ok_root_4_7_6_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.l.r suffix5892 = some suffix5925 := by decide +kernel

private theorem ok_root_4_7_6_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.l.l suffix5925 = some suffix5944 := by decide +kernel

private theorem ok_root_4_7_6_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.l.r suffix5944 = some suffix5977 := by decide +kernel

private theorem ok_root_4_7_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_6.l suffix5372 = some suffix5977 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.l T3_4.l T4_7.l T5_6.l suffix5373 = some suffix5977
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
            · exact ok_root_4_7_6_b16_b0
            · exact ok_root_4_7_6_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
            · exact ok_root_4_7_6_b16_b2
            · exact ok_root_4_7_6_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5421)
            · exact ok_root_4_7_6_b16_b4
            · exact ok_root_4_7_6_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5452)
            · exact ok_root_4_7_6_b16_b6
            · exact ok_root_4_7_6_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5496)
            · exact ok_root_4_7_6_b16_b8
            · exact ok_root_4_7_6_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5530)
            · exact ok_root_4_7_6_b16_b10
            · exact ok_root_4_7_6_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
            · exact ok_root_4_7_6_b16_b12
            · exact ok_root_4_7_6_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5643)
            · exact ok_root_4_7_6_b16_b14
            · exact ok_root_4_7_6_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
            · exact ok_root_4_7_6_b16_b16
            · exact ok_root_4_7_6_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_4_7_6_b16_b18
            · exact ok_root_4_7_6_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
            · exact ok_root_4_7_6_b16_b20
            · exact ok_root_4_7_6_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5735)
            · exact ok_root_4_7_6_b16_b22
            · exact ok_root_4_7_6_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5782)
            · exact ok_root_4_7_6_b16_b24
            · exact ok_root_4_7_6_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_4_7_6_b16_b26
            · exact ok_root_4_7_6_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5892)
            · exact ok_root_4_7_6_b16_b28
            · exact ok_root_4_7_6_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
            · exact ok_root_4_7_6_b16_b30
            · exact ok_root_4_7_6_b16_b31

private theorem ok_root_4_7_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l suffix5978 = some suffix6011 := by decide +kernel

private theorem ok_root_4_7_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r suffix6011 = some suffix6012 := by decide +kernel

private theorem ok_root_4_7_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.l suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_4_7_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.r suffix6013 = some suffix6014 := by decide +kernel

private theorem ok_root_4_7_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.l suffix6014 = some suffix6047 := by decide +kernel

private theorem ok_root_4_7_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.r suffix6047 = some suffix6048 := by decide +kernel

private theorem ok_root_4_7_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.l suffix6048 = some suffix6074 := by decide +kernel

private theorem ok_root_4_7_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.r suffix6074 = some suffix6075 := by decide +kernel

private theorem ok_root_4_7_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.l suffix6075 = some suffix6108 := by decide +kernel

private theorem ok_root_4_7_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.r suffix6108 = some suffix6136 := by decide +kernel

private theorem ok_root_4_7_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.l suffix6136 = some suffix6169 := by decide +kernel

private theorem ok_root_4_7_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.r suffix6169 = some suffix6193 := by decide +kernel

private theorem ok_root_4_7_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.l suffix6193 = some suffix6226 := by decide +kernel

private theorem ok_root_4_7_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.r suffix6226 = some suffix6259 := by decide +kernel

private theorem ok_root_4_7_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.l suffix6259 = some suffix6292 := by decide +kernel

private theorem ok_root_4_7_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.r suffix6292 = some suffix6325 := by decide +kernel

private theorem ok_root_4_7_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l suffix6325 = some suffix6357 := by decide +kernel

private theorem ok_root_4_7_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r suffix6357 = some suffix6358 := by decide +kernel

private theorem ok_root_4_7_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.l suffix6358 = some suffix6359 := by decide +kernel

private theorem ok_root_4_7_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.r suffix6359 = some suffix6360 := by decide +kernel

private theorem ok_root_4_7_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.l suffix6360 = some suffix6393 := by decide +kernel

private theorem ok_root_4_7_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.r suffix6393 = some suffix6423 := by decide +kernel

private theorem ok_root_4_7_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.l suffix6423 = some suffix6455 := by decide +kernel

private theorem ok_root_4_7_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.r suffix6455 = some suffix6488 := by decide +kernel

private theorem ok_root_4_7_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.l suffix6488 = some suffix6521 := by decide +kernel

private theorem ok_root_4_7_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.r suffix6521 = some suffix6553 := by decide +kernel

private theorem ok_root_4_7_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.l suffix6553 = some suffix6586 := by decide +kernel

private theorem ok_root_4_7_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.r suffix6586 = some suffix6619 := by decide +kernel

private theorem ok_root_4_7_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.l suffix6619 = some suffix6652 := by decide +kernel

private theorem ok_root_4_7_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.r suffix6652 = some suffix6685 := by decide +kernel

private theorem ok_root_4_7_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.l suffix6685 = some suffix6718 := by decide +kernel

private theorem ok_root_4_7_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.r suffix6718 = some suffix6751 := by decide +kernel

private theorem ok_root_4_7_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_6.r suffix5977 = some suffix6751 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.l T3_4.l T4_7.l T5_6.r suffix5978 = some suffix6751
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
            · exact ok_root_4_7_6_b17_b0
            · exact ok_root_4_7_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_4_7_6_b17_b2
            · exact ok_root_4_7_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
            · exact ok_root_4_7_6_b17_b4
            · exact ok_root_4_7_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_4_7_6_b17_b6
            · exact ok_root_4_7_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_4_7_6_b17_b8
            · exact ok_root_4_7_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_4_7_6_b17_b10
            · exact ok_root_4_7_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6226)
            · exact ok_root_4_7_6_b17_b12
            · exact ok_root_4_7_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
            · exact ok_root_4_7_6_b17_b14
            · exact ok_root_4_7_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
            · exact ok_root_4_7_6_b17_b16
            · exact ok_root_4_7_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6359)
            · exact ok_root_4_7_6_b17_b18
            · exact ok_root_4_7_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6393)
            · exact ok_root_4_7_6_b17_b20
            · exact ok_root_4_7_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_4_7_6_b17_b22
            · exact ok_root_4_7_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
            · exact ok_root_4_7_6_b17_b24
            · exact ok_root_4_7_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6586)
            · exact ok_root_4_7_6_b17_b26
            · exact ok_root_4_7_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
            · exact ok_root_4_7_6_b17_b28
            · exact ok_root_4_7_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
            · exact ok_root_4_7_6_b17_b30
            · exact ok_root_4_7_6_b17_b31

private theorem ok_root_4_7_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_6.l suffix6751 = some suffix6798 := by decide +kernel

private theorem ok_root_4_7_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_6.r suffix6798 = some suffix6918 := by decide +kernel

private theorem ok_root_4_7_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_6.l suffix6918 = some suffix7044 := by decide +kernel

private theorem ok_root_4_7_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.r.l T4_7.l.l T5_6.r.l suffix7045 = some suffix7046 := by decide +kernel

private theorem ok_root_4_7_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.r.l T4_7.l.l T5_6.r.r suffix7046 = some suffix7047 := by decide +kernel

private theorem ok_root_4_7_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.r.l T4_7.l.r T5_6.r.l suffix7047 = some suffix7048 := by decide +kernel

private theorem ok_root_4_7_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.r.l T4_7.l.r T5_6.r.r suffix7048 = some suffix7049 := by decide +kernel

private theorem ok_root_4_7_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.r.r T4_7.l.l T5_6.r.l suffix7049 = some suffix7050 := by decide +kernel

private theorem ok_root_4_7_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.r.r T4_7.l.l T5_6.r.r suffix7050 = some suffix7051 := by decide +kernel

private theorem ok_root_4_7_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.l T3_4.r.r T4_7.l.r T5_6.r.l suffix7051 = some suffix7051 := by decide +kernel

private theorem ok_root_4_7_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.l T3_4.r.r T4_7.l.r T5_6.r.r suffix7051 = some suffix7052 := by decide +kernel

private theorem ok_root_4_7_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.r.l T4_7.l.l T5_6.r.l suffix7052 = some suffix7085 := by decide +kernel

private theorem ok_root_4_7_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.r.l T4_7.l.l T5_6.r.r suffix7085 = some suffix7117 := by decide +kernel

private theorem ok_root_4_7_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.r.l T4_7.l.r T5_6.r.l suffix7117 = some suffix7147 := by decide +kernel

private theorem ok_root_4_7_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.r.l T4_7.l.r T5_6.r.r suffix7147 = some suffix7178 := by decide +kernel

private theorem ok_root_4_7_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.r.r T4_7.l.l T5_6.r.l suffix7178 = some suffix7179 := by decide +kernel

private theorem ok_root_4_7_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.r.r T4_7.l.l T5_6.r.r suffix7179 = some suffix7180 := by decide +kernel

private theorem ok_root_4_7_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.l.r T3_4.r.r T4_7.l.r T5_6.r.l suffix7180 = some suffix7181 := by decide +kernel

private theorem ok_root_4_7_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.l.r T3_4.r.r T4_7.l.r T5_6.r.r suffix7181 = some suffix7182 := by decide +kernel

private theorem ok_root_4_7_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.r.l T4_7.l.l T5_6.r.l suffix7182 = some suffix7204 := by decide +kernel

private theorem ok_root_4_7_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.r.l T4_7.l.l T5_6.r.r suffix7204 = some suffix7205 := by decide +kernel

private theorem ok_root_4_7_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.r.l T4_7.l.r T5_6.r.l suffix7205 = some suffix7223 := by decide +kernel

private theorem ok_root_4_7_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.r.l T4_7.l.r T5_6.r.r suffix7223 = some suffix7224 := by decide +kernel

private theorem ok_root_4_7_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.r.r T4_7.l.l T5_6.r.l suffix7224 = some suffix7225 := by decide +kernel

private theorem ok_root_4_7_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.r.r T4_7.l.l T5_6.r.r suffix7225 = some suffix7226 := by decide +kernel

private theorem ok_root_4_7_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.l T3_4.r.r T4_7.l.r T5_6.r.l suffix7226 = some suffix7227 := by decide +kernel

private theorem ok_root_4_7_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.l T3_4.r.r T4_7.l.r T5_6.r.r suffix7227 = some suffix7228 := by decide +kernel

private theorem ok_root_4_7_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.r.l T4_7.l.l T5_6.r.l suffix7228 = some suffix7261 := by decide +kernel

private theorem ok_root_4_7_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.r.l T4_7.l.l T5_6.r.r suffix7261 = some suffix7294 := by decide +kernel

private theorem ok_root_4_7_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.r.l T4_7.l.r T5_6.r.l suffix7294 = some suffix7327 := by decide +kernel

private theorem ok_root_4_7_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.r.l T4_7.l.r T5_6.r.r suffix7327 = some suffix7360 := by decide +kernel

private theorem ok_root_4_7_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.r.r T4_7.l.l T5_6.r.l suffix7360 = some suffix7361 := by decide +kernel

private theorem ok_root_4_7_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.r.r T4_7.l.l T5_6.r.r suffix7361 = some suffix7362 := by decide +kernel

private theorem ok_root_4_7_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.l.r T3_4.r.r T4_7.l.r T5_6.r.l suffix7362 = some suffix7363 := by decide +kernel

private theorem ok_root_4_7_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.l.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.l.r T3_4.r.r T4_7.l.r T5_6.r.r suffix7363 = some suffix7364 := by decide +kernel

private theorem ok_root_4_7_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_6.r suffix7044 = some suffix7364 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.l T3_4.r T4_7.l T5_6.r suffix7045 = some suffix7364
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7182)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
            · exact ok_root_4_7_6_b21_b0
            · exact ok_root_4_7_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7048)
            · exact ok_root_4_7_6_b21_b2
            · exact ok_root_4_7_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
            · exact ok_root_4_7_6_b21_b4
            · exact ok_root_4_7_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7051)
            · exact ok_root_4_7_6_b21_b6
            · exact ok_root_4_7_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7085)
            · exact ok_root_4_7_6_b21_b8
            · exact ok_root_4_7_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7147)
            · exact ok_root_4_7_6_b21_b10
            · exact ok_root_4_7_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
            · exact ok_root_4_7_6_b21_b12
            · exact ok_root_4_7_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7181)
            · exact ok_root_4_7_6_b21_b14
            · exact ok_root_4_7_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_4_7_6_b21_b16
            · exact ok_root_4_7_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7223)
            · exact ok_root_4_7_6_b21_b18
            · exact ok_root_4_7_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7225)
            · exact ok_root_4_7_6_b21_b20
            · exact ok_root_4_7_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7227)
            · exact ok_root_4_7_6_b21_b22
            · exact ok_root_4_7_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7261)
            · exact ok_root_4_7_6_b21_b24
            · exact ok_root_4_7_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7327)
            · exact ok_root_4_7_6_b21_b26
            · exact ok_root_4_7_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7361)
            · exact ok_root_4_7_6_b21_b28
            · exact ok_root_4_7_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_4_7_6_b21_b30
            · exact ok_root_4_7_6_b21_b31

private theorem ok_root_4_7_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_6.l suffix7364 = some suffix7377 := by decide +kernel

private theorem ok_root_4_7_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_6.r suffix7377 = some suffix7452 := by decide +kernel

private theorem ok_root_4_7_6_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.l suffix7453 = some suffix7486 := by decide +kernel

private theorem ok_root_4_7_6_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.r suffix7486 = some suffix7519 := by decide +kernel

private theorem ok_root_4_7_6_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.l suffix7519 = some suffix7520 := by decide +kernel

private theorem ok_root_4_7_6_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.r suffix7520 = some suffix7553 := by decide +kernel

private theorem ok_root_4_7_6_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.l suffix7553 = some suffix7586 := by decide +kernel

private theorem ok_root_4_7_6_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.r suffix7586 = some suffix7619 := by decide +kernel

private theorem ok_root_4_7_6_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.l suffix7619 = some suffix7649 := by decide +kernel

private theorem ok_root_4_7_6_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.r suffix7649 = some suffix7682 := by decide +kernel

private theorem ok_root_4_7_6_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.l suffix7682 = some suffix7708 := by decide +kernel

private theorem ok_root_4_7_6_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.r suffix7708 = some suffix7741 := by decide +kernel

private theorem ok_root_4_7_6_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.l suffix7741 = some suffix7742 := by decide +kernel

private theorem ok_root_4_7_6_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.r suffix7742 = some suffix7775 := by decide +kernel

private theorem ok_root_4_7_6_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.l suffix7775 = some suffix7808 := by decide +kernel

private theorem ok_root_4_7_6_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.r suffix7808 = some suffix7841 := by decide +kernel

private theorem ok_root_4_7_6_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.l suffix7841 = some suffix7871 := by decide +kernel

private theorem ok_root_4_7_6_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.r suffix7871 = some suffix7904 := by decide +kernel

private theorem ok_root_4_7_6_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.l suffix7904 = some suffix7936 := by decide +kernel

private theorem ok_root_4_7_6_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.r suffix7936 = some suffix7969 := by decide +kernel

private theorem ok_root_4_7_6_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.l suffix7969 = some suffix8002 := by decide +kernel

private theorem ok_root_4_7_6_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.r suffix8002 = some suffix8035 := by decide +kernel

private theorem ok_root_4_7_6_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.l suffix8035 = some suffix8066 := by decide +kernel

private theorem ok_root_4_7_6_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.r suffix8066 = some suffix8099 := by decide +kernel

private theorem ok_root_4_7_6_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.l suffix8099 = some suffix8131 := by decide +kernel

private theorem ok_root_4_7_6_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.r suffix8131 = some suffix8164 := by decide +kernel

private theorem ok_root_4_7_6_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.l suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_4_7_6_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.r suffix8165 = some suffix8197 := by decide +kernel

private theorem ok_root_4_7_6_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.l suffix8197 = some suffix8198 := by decide +kernel

private theorem ok_root_4_7_6_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.r suffix8198 = some suffix8231 := by decide +kernel

private theorem ok_root_4_7_6_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.l suffix8231 = some suffix8258 := by decide +kernel

private theorem ok_root_4_7_6_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.r suffix8258 = some suffix8291 := by decide +kernel

private theorem ok_root_4_7_6_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.l suffix8291 = some suffix8324 := by decide +kernel

private theorem ok_root_4_7_6_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.r suffix8324 = some suffix8357 := by decide +kernel

private theorem ok_root_4_7_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_6.l suffix7452 = some suffix8357 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.l T4_7.l T5_6.l suffix7453 = some suffix8357
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7904)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7486)
            · exact ok_root_4_7_6_b24_b0
            · exact ok_root_4_7_6_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7520)
            · exact ok_root_4_7_6_b24_b2
            · exact ok_root_4_7_6_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7586)
            · exact ok_root_4_7_6_b24_b4
            · exact ok_root_4_7_6_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7649)
            · exact ok_root_4_7_6_b24_b6
            · exact ok_root_4_7_6_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
            · exact ok_root_4_7_6_b24_b8
            · exact ok_root_4_7_6_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
            · exact ok_root_4_7_6_b24_b10
            · exact ok_root_4_7_6_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
            · exact ok_root_4_7_6_b24_b12
            · exact ok_root_4_7_6_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7871)
            · exact ok_root_4_7_6_b24_b14
            · exact ok_root_4_7_6_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_4_7_6_b24_b16
            · exact ok_root_4_7_6_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8002)
            · exact ok_root_4_7_6_b24_b18
            · exact ok_root_4_7_6_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_4_7_6_b24_b20
            · exact ok_root_4_7_6_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
            · exact ok_root_4_7_6_b24_b22
            · exact ok_root_4_7_6_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_4_7_6_b24_b24
            · exact ok_root_4_7_6_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_4_7_6_b24_b26
            · exact ok_root_4_7_6_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8258)
            · exact ok_root_4_7_6_b24_b28
            · exact ok_root_4_7_6_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8324)
            · exact ok_root_4_7_6_b24_b30
            · exact ok_root_4_7_6_b24_b31

private theorem ok_root_4_7_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.l suffix8358 = some suffix8391 := by decide +kernel

private theorem ok_root_4_7_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.r suffix8391 = some suffix8411 := by decide +kernel

private theorem ok_root_4_7_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.l suffix8411 = some suffix8444 := by decide +kernel

private theorem ok_root_4_7_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.r suffix8444 = some suffix8468 := by decide +kernel

private theorem ok_root_4_7_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.l suffix8468 = some suffix8501 := by decide +kernel

private theorem ok_root_4_7_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.r suffix8501 = some suffix8534 := by decide +kernel

private theorem ok_root_4_7_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.l suffix8534 = some suffix8567 := by decide +kernel

private theorem ok_root_4_7_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.r suffix8567 = some suffix8600 := by decide +kernel

private theorem ok_root_4_7_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.l suffix8600 = some suffix8629 := by decide +kernel

private theorem ok_root_4_7_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.r suffix8629 = some suffix8639 := by decide +kernel

private theorem ok_root_4_7_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.l suffix8639 = some suffix8668 := by decide +kernel

private theorem ok_root_4_7_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.r suffix8668 = some suffix8669 := by decide +kernel

private theorem ok_root_4_7_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.l suffix8669 = some suffix8702 := by decide +kernel

private theorem ok_root_4_7_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.r suffix8702 = some suffix8726 := by decide +kernel

private theorem ok_root_4_7_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.l suffix8726 = some suffix8759 := by decide +kernel

private theorem ok_root_4_7_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.r suffix8759 = some suffix8787 := by decide +kernel

private theorem ok_root_4_7_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.l suffix8787 = some suffix8820 := by decide +kernel

private theorem ok_root_4_7_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.r suffix8820 = some suffix8853 := by decide +kernel

private theorem ok_root_4_7_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.l suffix8853 = some suffix8886 := by decide +kernel

private theorem ok_root_4_7_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.r suffix8886 = some suffix8919 := by decide +kernel

private theorem ok_root_4_7_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.l suffix8919 = some suffix8952 := by decide +kernel

private theorem ok_root_4_7_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.r suffix8952 = some suffix8985 := by decide +kernel

private theorem ok_root_4_7_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.l suffix8985 = some suffix9018 := by decide +kernel

private theorem ok_root_4_7_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.r suffix9018 = some suffix9051 := by decide +kernel

private theorem ok_root_4_7_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.l suffix9051 = some suffix9084 := by decide +kernel

private theorem ok_root_4_7_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.r suffix9084 = some suffix9107 := by decide +kernel

private theorem ok_root_4_7_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.l suffix9107 = some suffix9140 := by decide +kernel

private theorem ok_root_4_7_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.r suffix9140 = some suffix9171 := by decide +kernel

private theorem ok_root_4_7_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.l suffix9171 = some suffix9204 := by decide +kernel

private theorem ok_root_4_7_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.r suffix9204 = some suffix9237 := by decide +kernel

private theorem ok_root_4_7_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.l suffix9237 = some suffix9270 := by decide +kernel

private theorem ok_root_4_7_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.r suffix9270 = some suffix9303 := by decide +kernel

private theorem ok_root_4_7_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_6.r suffix8357 = some suffix9303 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.l T4_7.l T5_6.r suffix8358 = some suffix9303
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8600)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
            · exact ok_root_4_7_6_b25_b0
            · exact ok_root_4_7_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8444)
            · exact ok_root_4_7_6_b25_b2
            · exact ok_root_4_7_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
            · exact ok_root_4_7_6_b25_b4
            · exact ok_root_4_7_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8567)
            · exact ok_root_4_7_6_b25_b6
            · exact ok_root_4_7_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8629)
            · exact ok_root_4_7_6_b25_b8
            · exact ok_root_4_7_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8668)
            · exact ok_root_4_7_6_b25_b10
            · exact ok_root_4_7_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8702)
            · exact ok_root_4_7_6_b25_b12
            · exact ok_root_4_7_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8759)
            · exact ok_root_4_7_6_b25_b14
            · exact ok_root_4_7_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9051)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
            · exact ok_root_4_7_6_b25_b16
            · exact ok_root_4_7_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_4_7_6_b25_b18
            · exact ok_root_4_7_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_4_7_6_b25_b20
            · exact ok_root_4_7_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9018)
            · exact ok_root_4_7_6_b25_b22
            · exact ok_root_4_7_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9084)
            · exact ok_root_4_7_6_b25_b24
            · exact ok_root_4_7_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9140)
            · exact ok_root_4_7_6_b25_b26
            · exact ok_root_4_7_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9204)
            · exact ok_root_4_7_6_b25_b28
            · exact ok_root_4_7_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9270)
            · exact ok_root_4_7_6_b25_b30
            · exact ok_root_4_7_6_b25_b31

private theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_6.l suffix9303 = some suffix9489 := by decide +kernel

private theorem ok_root_4_7_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.l suffix9490 = some suffix9491 := by decide +kernel

private theorem ok_root_4_7_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.r suffix9491 = some suffix9492 := by decide +kernel

private theorem ok_root_4_7_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.l suffix9492 = some suffix9492 := by decide +kernel

private theorem ok_root_4_7_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.r suffix9492 = some suffix9492 := by decide +kernel

private theorem ok_root_4_7_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.l suffix9492 = some suffix9493 := by decide +kernel

private theorem ok_root_4_7_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.r suffix9493 = some suffix9494 := by decide +kernel

private theorem ok_root_4_7_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.l suffix9494 = some suffix9495 := by decide +kernel

private theorem ok_root_4_7_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.r suffix9495 = some suffix9496 := by decide +kernel

private theorem ok_root_4_7_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.l suffix9496 = some suffix9497 := by decide +kernel

private theorem ok_root_4_7_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.r suffix9497 = some suffix9498 := by decide +kernel

private theorem ok_root_4_7_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.l suffix9498 = some suffix9498 := by decide +kernel

private theorem ok_root_4_7_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.r suffix9498 = some suffix9498 := by decide +kernel

private theorem ok_root_4_7_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.l suffix9498 = some suffix9499 := by decide +kernel

private theorem ok_root_4_7_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.r suffix9499 = some suffix9500 := by decide +kernel

private theorem ok_root_4_7_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.l suffix9500 = some suffix9501 := by decide +kernel

private theorem ok_root_4_7_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.r suffix9501 = some suffix9502 := by decide +kernel

private theorem ok_root_4_7_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.l suffix9502 = some suffix9535 := by decide +kernel

private theorem ok_root_4_7_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.r suffix9535 = some suffix9566 := by decide +kernel

private theorem ok_root_4_7_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.l suffix9566 = some suffix9567 := by decide +kernel

private theorem ok_root_4_7_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.r suffix9567 = some suffix9568 := by decide +kernel

private theorem ok_root_4_7_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.l suffix9568 = some suffix9601 := by decide +kernel

private theorem ok_root_4_7_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.r suffix9601 = some suffix9634 := by decide +kernel

private theorem ok_root_4_7_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.l suffix9634 = some suffix9635 := by decide +kernel

private theorem ok_root_4_7_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.r suffix9635 = some suffix9636 := by decide +kernel

private theorem ok_root_4_7_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.l suffix9636 = some suffix9669 := by decide +kernel

private theorem ok_root_4_7_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.r suffix9669 = some suffix9694 := by decide +kernel

private theorem ok_root_4_7_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.l suffix9694 = some suffix9695 := by decide +kernel

private theorem ok_root_4_7_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.r suffix9695 = some suffix9696 := by decide +kernel

private theorem ok_root_4_7_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.l suffix9696 = some suffix9729 := by decide +kernel

private theorem ok_root_4_7_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.r suffix9729 = some suffix9762 := by decide +kernel

private theorem ok_root_4_7_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.l suffix9762 = some suffix9763 := by decide +kernel

private theorem ok_root_4_7_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.r suffix9763 = some suffix9764 := by decide +kernel

private theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_6.r suffix9489 = some suffix9764 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.l T4_7.r T5_6.r suffix9490 = some suffix9764
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9502)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9496)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9491)
            · exact ok_root_4_7_6_b27_b0
            · exact ok_root_4_7_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9492)
            · exact ok_root_4_7_6_b27_b2
            · exact ok_root_4_7_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9493)
            · exact ok_root_4_7_6_b27_b4
            · exact ok_root_4_7_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9495)
            · exact ok_root_4_7_6_b27_b6
            · exact ok_root_4_7_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
            · exact ok_root_4_7_6_b27_b8
            · exact ok_root_4_7_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9498)
            · exact ok_root_4_7_6_b27_b10
            · exact ok_root_4_7_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
            · exact ok_root_4_7_6_b27_b12
            · exact ok_root_4_7_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
            · exact ok_root_4_7_6_b27_b14
            · exact ok_root_4_7_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_4_7_6_b27_b16
            · exact ok_root_4_7_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9567)
            · exact ok_root_4_7_6_b27_b18
            · exact ok_root_4_7_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9601)
            · exact ok_root_4_7_6_b27_b20
            · exact ok_root_4_7_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9635)
            · exact ok_root_4_7_6_b27_b22
            · exact ok_root_4_7_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9669)
            · exact ok_root_4_7_6_b27_b24
            · exact ok_root_4_7_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9695)
            · exact ok_root_4_7_6_b27_b26
            · exact ok_root_4_7_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
            · exact ok_root_4_7_6_b27_b28
            · exact ok_root_4_7_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9763)
            · exact ok_root_4_7_6_b27_b30
            · exact ok_root_4_7_6_b27_b31

private theorem ok_root_4_7_6_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.l.l suffix9765 = some suffix9780 := by decide +kernel

private theorem ok_root_4_7_6_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.l.r suffix9780 = some suffix9813 := by decide +kernel

private theorem ok_root_4_7_6_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.l.l suffix9813 = some suffix9814 := by decide +kernel

private theorem ok_root_4_7_6_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.l.r suffix9814 = some suffix9845 := by decide +kernel

private theorem ok_root_4_7_6_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.l.l suffix9845 = some suffix9845 := by decide +kernel

private theorem ok_root_4_7_6_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.l.r suffix9845 = some suffix9846 := by decide +kernel

private theorem ok_root_4_7_6_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.l.l suffix9846 = some suffix9846 := by decide +kernel

private theorem ok_root_4_7_6_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.l.r suffix9846 = some suffix9847 := by decide +kernel

private theorem ok_root_4_7_6_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.l.l suffix9847 = some suffix9848 := by decide +kernel

private theorem ok_root_4_7_6_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.l.r suffix9848 = some suffix9880 := by decide +kernel

private theorem ok_root_4_7_6_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.l.l suffix9880 = some suffix9881 := by decide +kernel

private theorem ok_root_4_7_6_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.l.r suffix9881 = some suffix9912 := by decide +kernel

private theorem ok_root_4_7_6_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.l.l suffix9912 = some suffix9912 := by decide +kernel

private theorem ok_root_4_7_6_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.l.r suffix9912 = some suffix9913 := by decide +kernel

private theorem ok_root_4_7_6_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.l.l suffix9913 = some suffix9913 := by decide +kernel

private theorem ok_root_4_7_6_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.l.r suffix9913 = some suffix9914 := by decide +kernel

private theorem ok_root_4_7_6_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.l.l suffix9914 = some suffix9923 := by decide +kernel

private theorem ok_root_4_7_6_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.l.r suffix9923 = some suffix9954 := by decide +kernel

private theorem ok_root_4_7_6_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.l.l suffix9954 = some suffix9967 := by decide +kernel

private theorem ok_root_4_7_6_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.l.r suffix9967 = some suffix10000 := by decide +kernel

private theorem ok_root_4_7_6_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.l.l suffix10000 = some suffix10000 := by decide +kernel

private theorem ok_root_4_7_6_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.l.r suffix10000 = some suffix10001 := by decide +kernel

private theorem ok_root_4_7_6_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.l.l suffix10001 = some suffix10001 := by decide +kernel

private theorem ok_root_4_7_6_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.l.r suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_4_7_6_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.l.l suffix10002 = some suffix10012 := by decide +kernel

private theorem ok_root_4_7_6_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.l.r suffix10012 = some suffix10044 := by decide +kernel

private theorem ok_root_4_7_6_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.l.l suffix10044 = some suffix10045 := by decide +kernel

private theorem ok_root_4_7_6_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.l.r suffix10045 = some suffix10078 := by decide +kernel

private theorem ok_root_4_7_6_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.l.l suffix10078 = some suffix10078 := by decide +kernel

private theorem ok_root_4_7_6_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.l.r suffix10078 = some suffix10079 := by decide +kernel

private theorem ok_root_4_7_6_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.l.l suffix10079 = some suffix10080 := by decide +kernel

private theorem ok_root_4_7_6_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.l.r suffix10080 = some suffix10081 := by decide +kernel

private theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_6.l suffix9764 = some suffix10081 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.r T4_7.l T5_6.l suffix9765 = some suffix10081
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
            · exact ok_root_4_7_6_b28_b0
            · exact ok_root_4_7_6_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9814)
            · exact ok_root_4_7_6_b28_b2
            · exact ok_root_4_7_6_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_4_7_6_b28_b4
            · exact ok_root_4_7_6_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
            · exact ok_root_4_7_6_b28_b6
            · exact ok_root_4_7_6_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
            · exact ok_root_4_7_6_b28_b8
            · exact ok_root_4_7_6_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9881)
            · exact ok_root_4_7_6_b28_b10
            · exact ok_root_4_7_6_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
            · exact ok_root_4_7_6_b28_b12
            · exact ok_root_4_7_6_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
            · exact ok_root_4_7_6_b28_b14
            · exact ok_root_4_7_6_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9923)
            · exact ok_root_4_7_6_b28_b16
            · exact ok_root_4_7_6_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_4_7_6_b28_b18
            · exact ok_root_4_7_6_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_4_7_6_b28_b20
            · exact ok_root_4_7_6_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_4_7_6_b28_b22
            · exact ok_root_4_7_6_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
            · exact ok_root_4_7_6_b28_b24
            · exact ok_root_4_7_6_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10045)
            · exact ok_root_4_7_6_b28_b26
            · exact ok_root_4_7_6_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10078)
            · exact ok_root_4_7_6_b28_b28
            · exact ok_root_4_7_6_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10080)
            · exact ok_root_4_7_6_b28_b30
            · exact ok_root_4_7_6_b28_b31

private theorem ok_root_4_7_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.l suffix10082 = some suffix10115 := by decide +kernel

private theorem ok_root_4_7_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.r suffix10115 = some suffix10147 := by decide +kernel

private theorem ok_root_4_7_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.l suffix10147 = some suffix10180 := by decide +kernel

private theorem ok_root_4_7_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.r suffix10180 = some suffix10213 := by decide +kernel

private theorem ok_root_4_7_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.l suffix10213 = some suffix10214 := by decide +kernel

private theorem ok_root_4_7_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.r suffix10214 = some suffix10215 := by decide +kernel

private theorem ok_root_4_7_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.l suffix10215 = some suffix10216 := by decide +kernel

private theorem ok_root_4_7_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.r suffix10216 = some suffix10217 := by decide +kernel

private theorem ok_root_4_7_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.l suffix10217 = some suffix10246 := by decide +kernel

private theorem ok_root_4_7_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.r suffix10246 = some suffix10262 := by decide +kernel

private theorem ok_root_4_7_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.l suffix10262 = some suffix10295 := by decide +kernel

private theorem ok_root_4_7_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.r suffix10295 = some suffix10323 := by decide +kernel

private theorem ok_root_4_7_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.l suffix10323 = some suffix10324 := by decide +kernel

private theorem ok_root_4_7_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.r suffix10324 = some suffix10325 := by decide +kernel

private theorem ok_root_4_7_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.l suffix10325 = some suffix10326 := by decide +kernel

private theorem ok_root_4_7_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.r suffix10326 = some suffix10327 := by decide +kernel

private theorem ok_root_4_7_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.l suffix10327 = some suffix10360 := by decide +kernel

private theorem ok_root_4_7_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.r suffix10360 = some suffix10393 := by decide +kernel

private theorem ok_root_4_7_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.l suffix10393 = some suffix10426 := by decide +kernel

private theorem ok_root_4_7_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.r suffix10426 = some suffix10459 := by decide +kernel

private theorem ok_root_4_7_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.l suffix10459 = some suffix10460 := by decide +kernel

private theorem ok_root_4_7_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.r suffix10460 = some suffix10461 := by decide +kernel

private theorem ok_root_4_7_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.l suffix10461 = some suffix10462 := by decide +kernel

private theorem ok_root_4_7_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.r suffix10462 = some suffix10463 := by decide +kernel

private theorem ok_root_4_7_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.l suffix10463 = some suffix10496 := by decide +kernel

private theorem ok_root_4_7_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.r suffix10496 = some suffix10526 := by decide +kernel

private theorem ok_root_4_7_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.l suffix10526 = some suffix10559 := by decide +kernel

private theorem ok_root_4_7_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.r suffix10559 = some suffix10592 := by decide +kernel

private theorem ok_root_4_7_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.l suffix10592 = some suffix10593 := by decide +kernel

private theorem ok_root_4_7_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.r suffix10593 = some suffix10594 := by decide +kernel

private theorem ok_root_4_7_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.l suffix10594 = some suffix10595 := by decide +kernel

private theorem ok_root_4_7_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.r suffix10595 = some suffix10596 := by decide +kernel

private theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_6.r suffix10081 = some suffix10596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_9.r T3_4.r T4_7.l T5_6.r suffix10082 = some suffix10596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10217)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10115)
            · exact ok_root_4_7_6_b29_b0
            · exact ok_root_4_7_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
            · exact ok_root_4_7_6_b29_b2
            · exact ok_root_4_7_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
            · exact ok_root_4_7_6_b29_b4
            · exact ok_root_4_7_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10216)
            · exact ok_root_4_7_6_b29_b6
            · exact ok_root_4_7_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
            · exact ok_root_4_7_6_b29_b8
            · exact ok_root_4_7_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
            · exact ok_root_4_7_6_b29_b10
            · exact ok_root_4_7_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10324)
            · exact ok_root_4_7_6_b29_b12
            · exact ok_root_4_7_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10326)
            · exact ok_root_4_7_6_b29_b14
            · exact ok_root_4_7_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10459)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
            · exact ok_root_4_7_6_b29_b16
            · exact ok_root_4_7_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10426)
            · exact ok_root_4_7_6_b29_b18
            · exact ok_root_4_7_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10460)
            · exact ok_root_4_7_6_b29_b20
            · exact ok_root_4_7_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
            · exact ok_root_4_7_6_b29_b22
            · exact ok_root_4_7_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10496)
            · exact ok_root_4_7_6_b29_b24
            · exact ok_root_4_7_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10559)
            · exact ok_root_4_7_6_b29_b26
            · exact ok_root_4_7_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10593)
            · exact ok_root_4_7_6_b29_b28
            · exact ok_root_4_7_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10595)
            · exact ok_root_4_7_6_b29_b30
            · exact ok_root_4_7_6_b29_b31

private theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_6.l suffix10596 = some suffix10668 := by decide +kernel

private theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_6.r suffix10668 = some suffix10825 := by decide +kernel

private theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_8 T2_9 T3_4 T4_7 T5_6 suffix4939 = some suffix10825 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_9 T3_4 T4_7 T5_6 suffix4940 = some suffix10825
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5372)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6798)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7377)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8357)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10668)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

private theorem ok_root_4_7_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.l suffix10826 = some suffix10828 := by decide +kernel

private theorem ok_root_4_7_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.l T5_7.r suffix10828 = some suffix10828 := by decide +kernel

private theorem ok_root_4_7_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.l suffix10828 = some suffix10829 := by decide +kernel

private theorem ok_root_4_7_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.l T4_7.r T5_7.r suffix10829 = some suffix10829 := by decide +kernel

private theorem ok_root_4_7_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.l suffix10829 = some suffix10830 := by decide +kernel

private theorem ok_root_4_7_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.l T5_7.r suffix10830 = some suffix10830 := by decide +kernel

private theorem ok_root_4_7_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.l suffix10830 = some suffix10831 := by decide +kernel

private theorem ok_root_4_7_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.l T3_4.r T4_7.r T5_7.r suffix10831 = some suffix10831 := by decide +kernel

private theorem ok_root_4_7_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.l suffix10831 = some suffix10832 := by decide +kernel

private theorem ok_root_4_7_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.l T5_7.r suffix10832 = some suffix10832 := by decide +kernel

private theorem ok_root_4_7_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.l suffix10832 = some suffix10832 := by decide +kernel

private theorem ok_root_4_7_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.l T4_7.r T5_7.r suffix10832 = some suffix10832 := by decide +kernel

private theorem ok_root_4_7_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.l suffix10832 = some suffix10833 := by decide +kernel

private theorem ok_root_4_7_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.l T5_7.r suffix10833 = some suffix10833 := by decide +kernel

private theorem ok_root_4_7_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.l suffix10833 = some suffix10833 := by decide +kernel

private theorem ok_root_4_7_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.l T2_9.r T3_4.r T4_7.r T5_7.r suffix10833 = some suffix10833 := by decide +kernel

private theorem ok_root_4_7_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.l suffix10833 = some suffix10925 := by decide +kernel

private theorem ok_root_4_7_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.l T5_7.r suffix10925 = some suffix10926 := by decide +kernel

private theorem ok_root_4_7_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.l suffix10926 = some suffix10963 := by decide +kernel

private theorem ok_root_4_7_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.l T4_7.r T5_7.r suffix10963 = some suffix10964 := by decide +kernel

private theorem ok_root_4_7_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.l suffix10964 = some suffix11043 := by decide +kernel

private theorem ok_root_4_7_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.l T5_7.r suffix11043 = some suffix11044 := by decide +kernel

private theorem ok_root_4_7_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.l suffix11044 = some suffix11087 := by decide +kernel

private theorem ok_root_4_7_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.l T3_4.r T4_7.r T5_7.r suffix11087 = some suffix11088 := by decide +kernel

private theorem ok_root_4_7_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.l suffix11088 = some suffix11262 := by decide +kernel

private theorem ok_root_4_7_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.l T5_7.r suffix11262 = some suffix11263 := by decide +kernel

private theorem ok_root_4_7_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.l suffix11263 = some suffix11334 := by decide +kernel

private theorem ok_root_4_7_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.l T4_7.r T5_7.r suffix11334 = some suffix11335 := by decide +kernel

private theorem ok_root_4_7_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.l suffix11335 = some suffix11495 := by decide +kernel

private theorem ok_root_4_7_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.l T5_7.r suffix11495 = some suffix11496 := by decide +kernel

private theorem ok_root_4_7_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.l suffix11496 = some suffix11581 := by decide +kernel

private theorem ok_root_4_7_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_8.r T2_9.r T3_4.r T4_7.r T5_7.r suffix11581 = some suffix11582 := by decide +kernel

private theorem ok_root_4_7_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_9.v).add T3_4.v).add T4_7.v).add T5_7.v) T1_8 T2_9 T3_4 T4_7 T5_7 suffix10825 = some suffix11582 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_9 T3_4 T4_7 T5_7 suffix10826 = some suffix11582
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
            · exact ok_root_4_7_7_b0
            · exact ok_root_4_7_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_4_7_7_b2
            · exact ok_root_4_7_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
            · exact ok_root_4_7_7_b4
            · exact ok_root_4_7_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10831)
            · exact ok_root_4_7_7_b6
            · exact ok_root_4_7_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_4_7_7_b8
            · exact ok_root_4_7_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_4_7_7_b10
            · exact ok_root_4_7_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
            · exact ok_root_4_7_7_b12
            · exact ok_root_4_7_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
            · exact ok_root_4_7_7_b14
            · exact ok_root_4_7_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
            · exact ok_root_4_7_7_b16
            · exact ok_root_4_7_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
            · exact ok_root_4_7_7_b18
            · exact ok_root_4_7_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11043)
            · exact ok_root_4_7_7_b20
            · exact ok_root_4_7_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_4_7_7_b22
            · exact ok_root_4_7_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11262)
            · exact ok_root_4_7_7_b24
            · exact ok_root_4_7_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11334)
            · exact ok_root_4_7_7_b26
            · exact ok_root_4_7_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
            · exact ok_root_4_7_7_b28
            · exact ok_root_4_7_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11581)
            · exact ok_root_4_7_7_b30
            · exact ok_root_4_7_7_b31

private theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix11582 = some suffix11583 := by decide +kernel

private theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix11583 = some suffix11583 := by decide +kernel

private theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix11583 = some suffix11583 := by decide +kernel

private theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix11583 = some suffix11583 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix4889 = some suffix11583 := by
  have h12 : allH [] run_root_4_7 suffix11583 = some suffix11583 := rfl
  have h11 := prepend (f := run_root_4_7) ok_root_4_7_11 h12
  have h10 := prepend (f := run_root_4_7) ok_root_4_7_10 h11
  have h9 := prepend (f := run_root_4_7) ok_root_4_7_9 h10
  have h8 := prepend (f := run_root_4_7) ok_root_4_7_8 h9
  have h7 := prepend (f := run_root_4_7) ok_root_4_7_7 h8
  have h6 := prepend (f := run_root_4_7) ok_root_4_7_6 h7
  have h5 := prepend (f := run_root_4_7) ok_root_4_7_5 h6
  have h4 := prepend (f := run_root_4_7) ok_root_4_7_4 h5
  have h3 := prepend (f := run_root_4_7) ok_root_4_7_3 h4
  have h2 := prepend (f := run_root_4_7) ok_root_4_7_2 h3
  have h1 := prepend (f := run_root_4_7) ok_root_4_7_1 h2
  have h0 := prepend (f := run_root_4_7) ok_root_4_7_0 h1
  exact h0

private theorem ok_root_4_8 : run_root_4 T4_8 suffix11583 = some suffix11595 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix11595 = some suffix11598 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix11598 = some suffix11601 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix11601 = some suffix11601 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2633 = some suffix11601 := by
  have h12 : allH [] run_root_4 suffix11601 = some suffix11601 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix11601 = some suffix11632 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11632 = some suffix11634 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11634 = some suffix11641 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11641 = some suffix11648 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11648 = some suffix11674 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11674 = some suffix11706 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11706 = some suffix11722 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_9.v) T1_8 T2_9 L3 L4 L5 suffix0 = some suffix11722 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_9 L3 L4 L5 hs_8_9 = true := by
  rw [Replay08_09.original]
  exact Replay08_09.checked
#print axioms sub2_8_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
