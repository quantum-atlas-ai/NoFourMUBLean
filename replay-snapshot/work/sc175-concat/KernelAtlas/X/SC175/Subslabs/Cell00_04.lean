import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_4.v).add v.v) T1_0 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix19 = some suffix112 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix112 = some suffix141 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix141 = some suffix188 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix188 = some suffix352 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix352 = some suffix376 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix376 = some suffix381 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix381 = some suffix392 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add v.v) T1_0 T2_4 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix392 = some suffix392 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix392 = some suffix392 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix392 = some suffix400 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_4 T3_8 T4_3 v

private theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.l suffix401 = some suffix402 := by decide +kernel

private theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.l T5_0.r suffix402 = some suffix403 := by decide +kernel

private theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.l suffix403 = some suffix403 := by decide +kernel

private theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.l T4_3.r T5_0.r suffix403 = some suffix404 := by decide +kernel

private theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.l suffix404 = some suffix405 := by decide +kernel

private theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.l T5_0.r suffix405 = some suffix406 := by decide +kernel

private theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.l suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_8.r T4_3.r T5_0.r suffix407 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.l suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.l T5_0.r suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.l suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.l T4_3.r T5_0.r suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.l suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.l T5_0.r suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.l suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_8.r T4_3.r T5_0.r suffix416 = some suffix416 := by decide +kernel

private theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.l suffix416 = some suffix423 := by decide +kernel

private theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.l T5_0.r suffix423 = some suffix446 := by decide +kernel

private theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.l suffix446 = some suffix450 := by decide +kernel

private theorem ok_root_8_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.l T4_3.r T5_0.r suffix450 = some suffix463 := by decide +kernel

private theorem ok_root_8_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.l suffix463 = some suffix506 := by decide +kernel

private theorem ok_root_8_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.r T4_3.l T5_0.r suffix506 = some suffix629 := by decide +kernel

private theorem ok_root_8_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.l suffix629 = some suffix673 := by decide +kernel

private theorem ok_root_8_3_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix674 = some suffix675 := by decide +kernel

private theorem ok_root_8_3_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix675 = some suffix676 := by decide +kernel

private theorem ok_root_8_3_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix676 = some suffix677 := by decide +kernel

private theorem ok_root_8_3_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix677 = some suffix678 := by decide +kernel

private theorem ok_root_8_3_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix678 = some suffix679 := by decide +kernel

private theorem ok_root_8_3_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix679 = some suffix680 := by decide +kernel

private theorem ok_root_8_3_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix680 = some suffix681 := by decide +kernel

private theorem ok_root_8_3_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix681 = some suffix714 := by decide +kernel

private theorem ok_root_8_3_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_8_3_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix715 = some suffix716 := by decide +kernel

private theorem ok_root_8_3_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix716 = some suffix716 := by decide +kernel

private theorem ok_root_8_3_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix716 = some suffix717 := by decide +kernel

private theorem ok_root_8_3_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix717 = some suffix718 := by decide +kernel

private theorem ok_root_8_3_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix718 = some suffix719 := by decide +kernel

private theorem ok_root_8_3_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix719 = some suffix720 := by decide +kernel

private theorem ok_root_8_3_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix720 = some suffix721 := by decide +kernel

private theorem ok_root_8_3_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix721 = some suffix754 := by decide +kernel

private theorem ok_root_8_3_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix754 = some suffix787 := by decide +kernel

private theorem ok_root_8_3_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix787 = some suffix818 := by decide +kernel

private theorem ok_root_8_3_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix818 = some suffix851 := by decide +kernel

private theorem ok_root_8_3_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix851 = some suffix884 := by decide +kernel

private theorem ok_root_8_3_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix884 = some suffix917 := by decide +kernel

private theorem ok_root_8_3_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix917 = some suffix950 := by decide +kernel

private theorem ok_root_8_3_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix950 = some suffix983 := by decide +kernel

private theorem ok_root_8_3_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_8_3_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_8_3_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix985 = some suffix986 := by decide +kernel

private theorem ok_root_8_3_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix986 = some suffix987 := by decide +kernel

private theorem ok_root_8_3_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix987 = some suffix988 := by decide +kernel

private theorem ok_root_8_3_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix988 = some suffix989 := by decide +kernel

private theorem ok_root_8_3_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix989 = some suffix990 := by decide +kernel

private theorem ok_root_8_3_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_8_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.r suffix673 = some suffix991 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_8.r T4_3.r T5_0.r suffix674 = some suffix991
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix721)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix675)
            · exact ok_root_8_3_0_b23_b0
            · exact ok_root_8_3_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_8_3_0_b23_b2
            · exact ok_root_8_3_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_8_3_0_b23_b4
            · exact ok_root_8_3_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
            · exact ok_root_8_3_0_b23_b6
            · exact ok_root_8_3_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_8_3_0_b23_b8
            · exact ok_root_8_3_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_8_3_0_b23_b10
            · exact ok_root_8_3_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix718)
            · exact ok_root_8_3_0_b23_b12
            · exact ok_root_8_3_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_8_3_0_b23_b14
            · exact ok_root_8_3_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_8_3_0_b23_b16
            · exact ok_root_8_3_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_8_3_0_b23_b18
            · exact ok_root_8_3_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_8_3_0_b23_b20
            · exact ok_root_8_3_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_8_3_0_b23_b22
            · exact ok_root_8_3_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_8_3_0_b23_b24
            · exact ok_root_8_3_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_3_0_b23_b26
            · exact ok_root_8_3_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_8_3_0_b23_b28
            · exact ok_root_8_3_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
            · exact ok_root_8_3_0_b23_b30
            · exact ok_root_8_3_0_b23_b31

private theorem ok_root_8_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.l suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_8_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.l T5_0.r suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_8_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.l suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_8_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.l T4_3.r T5_0.r suffix991 = some suffix991 := by decide +kernel

private theorem ok_root_8_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.l suffix991 = some suffix992 := by decide +kernel

private theorem ok_root_8_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.l T5_0.r suffix992 = some suffix993 := by decide +kernel

private theorem ok_root_8_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.l suffix993 = some suffix994 := by decide +kernel

private theorem ok_root_8_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_8.r T4_3.r T5_0.r suffix994 = some suffix995 := by decide +kernel

private theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_0 T2_4 T3_8 T4_3 T5_0 suffix400 = some suffix995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_8 T4_3 T5_0 suffix401 = some suffix995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

private theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix995 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix1203 = some suffix1203 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix1203 = some suffix1207 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix400 = some suffix1207 := by
  have h12 : allH [] run_root_8_3 suffix1207 = some suffix1207 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_4 T3_8 T4_4 v

private theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix1207 = some suffix1329 := by decide +kernel

private theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.l suffix1330 = some suffix1330 := by decide +kernel

private theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.l T5_1.r suffix1330 = some suffix1330 := by decide +kernel

private theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.l suffix1330 = some suffix1330 := by decide +kernel

private theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.l T4_4.r T5_1.r suffix1330 = some suffix1330 := by decide +kernel

private theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.l suffix1330 = some suffix1336 := by decide +kernel

private theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.l T5_1.r suffix1336 = some suffix1337 := by decide +kernel

private theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.l suffix1337 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_8.r T4_4.r T5_1.r suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.l suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.l T5_1.r suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.l suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.l T4_4.r T5_1.r suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.l suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.l T5_1.r suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.l suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_8.r T4_4.r T5_1.r suffix1338 = some suffix1338 := by decide +kernel

private theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.l suffix1338 = some suffix1342 := by decide +kernel

private theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.l T5_1.r suffix1342 = some suffix1343 := by decide +kernel

private theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.l suffix1343 = some suffix1343 := by decide +kernel

private theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.l T4_4.r T5_1.r suffix1343 = some suffix1343 := by decide +kernel

private theorem ok_root_8_4_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix1344 = some suffix1345 := by decide +kernel

private theorem ok_root_8_4_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix1345 = some suffix1346 := by decide +kernel

private theorem ok_root_8_4_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix1346 = some suffix1347 := by decide +kernel

private theorem ok_root_8_4_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix1347 = some suffix1348 := by decide +kernel

private theorem ok_root_8_4_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix1348 = some suffix1381 := by decide +kernel

private theorem ok_root_8_4_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix1381 = some suffix1404 := by decide +kernel

private theorem ok_root_8_4_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix1404 = some suffix1427 := by decide +kernel

private theorem ok_root_8_4_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix1427 = some suffix1447 := by decide +kernel

private theorem ok_root_8_4_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix1447 = some suffix1447 := by decide +kernel

private theorem ok_root_8_4_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix1447 = some suffix1447 := by decide +kernel

private theorem ok_root_8_4_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix1447 = some suffix1447 := by decide +kernel

private theorem ok_root_8_4_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix1447 = some suffix1447 := by decide +kernel

private theorem ok_root_8_4_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix1447 = some suffix1448 := by decide +kernel

private theorem ok_root_8_4_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_8_4_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_8_4_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_8_4_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix1451 = some suffix1482 := by decide +kernel

private theorem ok_root_8_4_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_8_4_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix1483 = some suffix1484 := by decide +kernel

private theorem ok_root_8_4_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix1484 = some suffix1485 := by decide +kernel

private theorem ok_root_8_4_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix1485 = some suffix1518 := by decide +kernel

private theorem ok_root_8_4_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix1518 = some suffix1551 := by decide +kernel

private theorem ok_root_8_4_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix1551 = some suffix1584 := by decide +kernel

private theorem ok_root_8_4_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix1584 = some suffix1617 := by decide +kernel

private theorem ok_root_8_4_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix1617 = some suffix1618 := by decide +kernel

private theorem ok_root_8_4_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix1618 = some suffix1619 := by decide +kernel

private theorem ok_root_8_4_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix1619 = some suffix1620 := by decide +kernel

private theorem ok_root_8_4_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix1620 = some suffix1621 := by decide +kernel

private theorem ok_root_8_4_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix1621 = some suffix1622 := by decide +kernel

private theorem ok_root_8_4_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix1622 = some suffix1623 := by decide +kernel

private theorem ok_root_8_4_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_8_4_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.l suffix1343 = some suffix1625 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.l suffix1344 = some suffix1625
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_8_4_1_b20_b0
            · exact ok_root_8_4_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_8_4_1_b20_b2
            · exact ok_root_8_4_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_8_4_1_b20_b4
            · exact ok_root_8_4_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_8_4_1_b20_b6
            · exact ok_root_8_4_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_4_1_b20_b8
            · exact ok_root_8_4_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
            · exact ok_root_8_4_1_b20_b10
            · exact ok_root_8_4_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_4_1_b20_b12
            · exact ok_root_8_4_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_4_1_b20_b14
            · exact ok_root_8_4_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_8_4_1_b20_b16
            · exact ok_root_8_4_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_8_4_1_b20_b18
            · exact ok_root_8_4_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_8_4_1_b20_b20
            · exact ok_root_8_4_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
            · exact ok_root_8_4_1_b20_b22
            · exact ok_root_8_4_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_8_4_1_b20_b24
            · exact ok_root_8_4_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_8_4_1_b20_b26
            · exact ok_root_8_4_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_8_4_1_b20_b28
            · exact ok_root_8_4_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_8_4_1_b20_b30
            · exact ok_root_8_4_1_b20_b31

private theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.l T5_1.r suffix1625 = some suffix1635 := by decide +kernel

private theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.l suffix1635 = some suffix1644 := by decide +kernel

private theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_8.r T4_4.r T5_1.r suffix1644 = some suffix1649 := by decide +kernel

private theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.l suffix1649 = some suffix1649 := by decide +kernel

private theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.l T5_1.r suffix1649 = some suffix1649 := by decide +kernel

private theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.l suffix1649 = some suffix1649 := by decide +kernel

private theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.l T4_4.r T5_1.r suffix1649 = some suffix1649 := by decide +kernel

private theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.l suffix1649 = some suffix1652 := by decide +kernel

private theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.l T5_1.r suffix1652 = some suffix1652 := by decide +kernel

private theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.l suffix1652 = some suffix1652 := by decide +kernel

private theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_8.r T4_4.r T5_1.r suffix1652 = some suffix1652 := by decide +kernel

private theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_0 T2_4 T3_8 T4_4 T5_1 suffix1329 = some suffix1652 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_8 T4_4 T5_1 suffix1330 = some suffix1652
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix1652 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix1653 = some suffix1653 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix1207 = some suffix1653 := by
  have h12 : allH [] run_root_8_4 suffix1653 = some suffix1653 := rfl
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

private theorem ok_root_8_5 : run_root_8 T4_5 suffix1653 = some suffix1655 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix392 = some suffix1655 := by
  have h12 : allH [] run_root_8 suffix1655 = some suffix1655 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add v.v) T1_0 T2_4 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix1655 = some suffix1655 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix1655 = some suffix1658 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_4 T3_9 T4_3 v

private theorem ok_root_9_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.l suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_9_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.l T5_0.r suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_9_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.l suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_9_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_3.r T5_0.r suffix1662 = some suffix1670 := by decide +kernel

private theorem ok_root_9_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.l suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_9_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.l T5_0.r suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_9_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.l suffix1670 = some suffix1670 := by decide +kernel

private theorem ok_root_9_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_3.r T5_0.r suffix1670 = some suffix1671 := by decide +kernel

private theorem ok_root_9_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.l suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_9_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.l T5_0.r suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_9_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.l suffix1671 = some suffix1671 := by decide +kernel

private theorem ok_root_9_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_3.r T5_0.r suffix1671 = some suffix1672 := by decide +kernel

private theorem ok_root_9_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.l suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_9_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.l T5_0.r suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_9_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.l suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_9_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_3.r T5_0.r suffix1672 = some suffix1672 := by decide +kernel

private theorem ok_root_9_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.l suffix1672 = some suffix1676 := by decide +kernel

private theorem ok_root_9_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_3.l T5_0.r suffix1676 = some suffix1690 := by decide +kernel

private theorem ok_root_9_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.l suffix1690 = some suffix1706 := by decide +kernel

private theorem ok_root_9_3_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix1707 = some suffix1708 := by decide +kernel

private theorem ok_root_9_3_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix1708 = some suffix1709 := by decide +kernel

private theorem ok_root_9_3_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix1709 = some suffix1710 := by decide +kernel

private theorem ok_root_9_3_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix1710 = some suffix1743 := by decide +kernel

private theorem ok_root_9_3_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix1743 = some suffix1744 := by decide +kernel

private theorem ok_root_9_3_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix1744 = some suffix1745 := by decide +kernel

private theorem ok_root_9_3_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix1745 = some suffix1746 := by decide +kernel

private theorem ok_root_9_3_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix1746 = some suffix1747 := by decide +kernel

private theorem ok_root_9_3_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix1747 = some suffix1748 := by decide +kernel

private theorem ok_root_9_3_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix1748 = some suffix1749 := by decide +kernel

private theorem ok_root_9_3_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix1749 = some suffix1750 := by decide +kernel

private theorem ok_root_9_3_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix1750 = some suffix1751 := by decide +kernel

private theorem ok_root_9_3_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix1751 = some suffix1752 := by decide +kernel

private theorem ok_root_9_3_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix1752 = some suffix1753 := by decide +kernel

private theorem ok_root_9_3_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix1753 = some suffix1754 := by decide +kernel

private theorem ok_root_9_3_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_9_3_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix1755 = some suffix1788 := by decide +kernel

private theorem ok_root_9_3_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix1788 = some suffix1821 := by decide +kernel

private theorem ok_root_9_3_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix1821 = some suffix1854 := by decide +kernel

private theorem ok_root_9_3_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix1854 = some suffix1887 := by decide +kernel

private theorem ok_root_9_3_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix1887 = some suffix1888 := by decide +kernel

private theorem ok_root_9_3_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix1888 = some suffix1889 := by decide +kernel

private theorem ok_root_9_3_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix1889 = some suffix1920 := by decide +kernel

private theorem ok_root_9_3_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix1920 = some suffix1953 := by decide +kernel

private theorem ok_root_9_3_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix1953 = some suffix1978 := by decide +kernel

private theorem ok_root_9_3_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix1978 = some suffix1979 := by decide +kernel

private theorem ok_root_9_3_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix1979 = some suffix2011 := by decide +kernel

private theorem ok_root_9_3_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix2011 = some suffix2044 := by decide +kernel

private theorem ok_root_9_3_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix2044 = some suffix2045 := by decide +kernel

private theorem ok_root_9_3_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix2045 = some suffix2046 := by decide +kernel

private theorem ok_root_9_3_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix2046 = some suffix2047 := by decide +kernel

private theorem ok_root_9_3_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix2047 = some suffix2080 := by decide +kernel

private theorem ok_root_9_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.r suffix1706 = some suffix2080 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_3.r T5_0.r suffix1707 = some suffix2080
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_9_3_0_b19_b0
            · exact ok_root_9_3_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_9_3_0_b19_b2
            · exact ok_root_9_3_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
            · exact ok_root_9_3_0_b19_b4
            · exact ok_root_9_3_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
            · exact ok_root_9_3_0_b19_b6
            · exact ok_root_9_3_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1748)
            · exact ok_root_9_3_0_b19_b8
            · exact ok_root_9_3_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
            · exact ok_root_9_3_0_b19_b10
            · exact ok_root_9_3_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_9_3_0_b19_b12
            · exact ok_root_9_3_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_3_0_b19_b14
            · exact ok_root_9_3_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
            · exact ok_root_9_3_0_b19_b16
            · exact ok_root_9_3_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_9_3_0_b19_b18
            · exact ok_root_9_3_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
            · exact ok_root_9_3_0_b19_b20
            · exact ok_root_9_3_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
            · exact ok_root_9_3_0_b19_b22
            · exact ok_root_9_3_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_9_3_0_b19_b24
            · exact ok_root_9_3_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2011)
            · exact ok_root_9_3_0_b19_b26
            · exact ok_root_9_3_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2045)
            · exact ok_root_9_3_0_b19_b28
            · exact ok_root_9_3_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
            · exact ok_root_9_3_0_b19_b30
            · exact ok_root_9_3_0_b19_b31

private theorem ok_root_9_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.l suffix2080 = some suffix2080 := by decide +kernel

private theorem ok_root_9_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.l T5_0.r suffix2080 = some suffix2081 := by decide +kernel

private theorem ok_root_9_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.l suffix2081 = some suffix2082 := by decide +kernel

private theorem ok_root_9_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_3.r T5_0.r suffix2082 = some suffix2094 := by decide +kernel

private theorem ok_root_9_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.l suffix2094 = some suffix2095 := by decide +kernel

private theorem ok_root_9_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.l T5_0.r suffix2095 = some suffix2096 := by decide +kernel

private theorem ok_root_9_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.l suffix2096 = some suffix2097 := by decide +kernel

private theorem ok_root_9_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.r suffix2097 = some suffix2109 := by decide +kernel

private theorem ok_root_9_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.l suffix2109 = some suffix2109 := by decide +kernel

private theorem ok_root_9_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.r suffix2109 = some suffix2109 := by decide +kernel

private theorem ok_root_9_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.l suffix2109 = some suffix2110 := by decide +kernel

private theorem ok_root_9_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.r suffix2110 = some suffix2111 := by decide +kernel

private theorem ok_root_9_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_3.v).add T5_0.v) T1_0 T2_4 T3_9 T4_3 T5_0 suffix1658 = some suffix2111 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_9 T4_3 T5_0 suffix1659 = some suffix2111
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
            · exact ok_root_9_3_0_b0
            · exact ok_root_9_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_9_3_0_b2
            · exact ok_root_9_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_3_0_b4
            · exact ok_root_9_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_3_0_b6
            · exact ok_root_9_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_9_3_0_b8
            · exact ok_root_9_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_9_3_0_b10
            · exact ok_root_9_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_3_0_b12
            · exact ok_root_9_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_3_0_b14
            · exact ok_root_9_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_9_3_0_b16
            · exact ok_root_9_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_9_3_0_b18
            · exact ok_root_9_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
            · exact ok_root_9_3_0_b20
            · exact ok_root_9_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
            · exact ok_root_9_3_0_b22
            · exact ok_root_9_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2095)
            · exact ok_root_9_3_0_b24
            · exact ok_root_9_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_9_3_0_b26
            · exact ok_root_9_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_9_3_0_b28
            · exact ok_root_9_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
            · exact ok_root_9_3_0_b30
            · exact ok_root_9_3_0_b31

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix2111 = some suffix2262 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix2262 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix2263 = some suffix2263 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix2263 = some suffix2265 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix1658 = some suffix2265 := by
  have h12 : allH [] run_root_9_3 suffix2265 = some suffix2265 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_4.v).add v.v) T1_0 T2_4 T3_9 T4_4 v

private theorem ok_root_9_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.l suffix2266 = some suffix2267 := by decide +kernel

private theorem ok_root_9_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.r suffix2267 = some suffix2276 := by decide +kernel

private theorem ok_root_9_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.l suffix2276 = some suffix2276 := by decide +kernel

private theorem ok_root_9_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.r suffix2276 = some suffix2277 := by decide +kernel

private theorem ok_root_9_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.l suffix2277 = some suffix2277 := by decide +kernel

private theorem ok_root_9_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.r suffix2277 = some suffix2278 := by decide +kernel

private theorem ok_root_9_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.l suffix2278 = some suffix2278 := by decide +kernel

private theorem ok_root_9_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.r suffix2278 = some suffix2279 := by decide +kernel

private theorem ok_root_9_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.l suffix2279 = some suffix2279 := by decide +kernel

private theorem ok_root_9_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.r suffix2279 = some suffix2280 := by decide +kernel

private theorem ok_root_9_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.l suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_9_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.r suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_9_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.l suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_9_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.r suffix2280 = some suffix2281 := by decide +kernel

private theorem ok_root_9_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.l suffix2281 = some suffix2281 := by decide +kernel

private theorem ok_root_9_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.r suffix2281 = some suffix2281 := by decide +kernel

private theorem ok_root_9_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.l suffix2281 = some suffix2290 := by decide +kernel

private theorem ok_root_9_4_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix2291 = some suffix2292 := by decide +kernel

private theorem ok_root_9_4_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix2292 = some suffix2325 := by decide +kernel

private theorem ok_root_9_4_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix2325 = some suffix2326 := by decide +kernel

private theorem ok_root_9_4_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix2326 = some suffix2327 := by decide +kernel

private theorem ok_root_9_4_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix2327 = some suffix2328 := by decide +kernel

private theorem ok_root_9_4_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix2328 = some suffix2358 := by decide +kernel

private theorem ok_root_9_4_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix2358 = some suffix2359 := by decide +kernel

private theorem ok_root_9_4_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix2359 = some suffix2360 := by decide +kernel

private theorem ok_root_9_4_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix2360 = some suffix2361 := by decide +kernel

private theorem ok_root_9_4_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix2361 = some suffix2362 := by decide +kernel

private theorem ok_root_9_4_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix2362 = some suffix2363 := by decide +kernel

private theorem ok_root_9_4_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix2363 = some suffix2364 := by decide +kernel

private theorem ok_root_9_4_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_9_4_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_9_4_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_9_4_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix2367 = some suffix2368 := by decide +kernel

private theorem ok_root_9_4_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix2368 = some suffix2401 := by decide +kernel

private theorem ok_root_9_4_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix2401 = some suffix2434 := by decide +kernel

private theorem ok_root_9_4_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_9_4_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix2435 = some suffix2468 := by decide +kernel

private theorem ok_root_9_4_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix2468 = some suffix2498 := by decide +kernel

private theorem ok_root_9_4_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix2498 = some suffix2531 := by decide +kernel

private theorem ok_root_9_4_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_9_4_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix2532 = some suffix2565 := by decide +kernel

private theorem ok_root_9_4_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix2565 = some suffix2566 := by decide +kernel

private theorem ok_root_9_4_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix2566 = some suffix2599 := by decide +kernel

private theorem ok_root_9_4_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix2599 = some suffix2600 := by decide +kernel

private theorem ok_root_9_4_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix2600 = some suffix2627 := by decide +kernel

private theorem ok_root_9_4_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix2627 = some suffix2628 := by decide +kernel

private theorem ok_root_9_4_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix2628 = some suffix2661 := by decide +kernel

private theorem ok_root_9_4_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_9_4_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix2662 = some suffix2695 := by decide +kernel

private theorem ok_root_9_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.r suffix2290 = some suffix2695 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.r suffix2291 = some suffix2695
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_4_0_b17_b0
            · exact ok_root_9_4_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_9_4_0_b17_b2
            · exact ok_root_9_4_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_9_4_0_b17_b4
            · exact ok_root_9_4_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2359)
            · exact ok_root_9_4_0_b17_b6
            · exact ok_root_9_4_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2361)
            · exact ok_root_9_4_0_b17_b8
            · exact ok_root_9_4_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_9_4_0_b17_b10
            · exact ok_root_9_4_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_9_4_0_b17_b12
            · exact ok_root_9_4_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_9_4_0_b17_b14
            · exact ok_root_9_4_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
            · exact ok_root_9_4_0_b17_b16
            · exact ok_root_9_4_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_9_4_0_b17_b18
            · exact ok_root_9_4_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_9_4_0_b17_b20
            · exact ok_root_9_4_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_9_4_0_b17_b22
            · exact ok_root_9_4_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_9_4_0_b17_b24
            · exact ok_root_9_4_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_9_4_0_b17_b26
            · exact ok_root_9_4_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2628)
            · exact ok_root_9_4_0_b17_b28
            · exact ok_root_9_4_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_9_4_0_b17_b30
            · exact ok_root_9_4_0_b17_b31

private theorem ok_root_9_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.l suffix2695 = some suffix2696 := by decide +kernel

private theorem ok_root_9_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.r suffix2696 = some suffix2709 := by decide +kernel

private theorem ok_root_9_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.l suffix2709 = some suffix2710 := by decide +kernel

private theorem ok_root_9_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.r suffix2710 = some suffix2813 := by decide +kernel

private theorem ok_root_9_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.l suffix2813 = some suffix2814 := by decide +kernel

private theorem ok_root_9_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.r suffix2814 = some suffix2826 := by decide +kernel

private theorem ok_root_9_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.l suffix2826 = some suffix2827 := by decide +kernel

private theorem ok_root_9_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.r suffix2827 = some suffix2840 := by decide +kernel

private theorem ok_root_9_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_4.r T5_0.l suffix2840 = some suffix2840 := by decide +kernel

private theorem ok_root_9_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_4.r T5_0.r suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_9_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_4.l T5_0.l suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_9_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_4.l T5_0.r suffix2842 = some suffix2854 := by decide +kernel

private theorem ok_root_9_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_4.r T5_0.l suffix2854 = some suffix2854 := by decide +kernel

private theorem ok_root_9_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_4.r T5_0.r suffix2854 = some suffix2857 := by decide +kernel

private theorem ok_root_9_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_4.v).add T5_0.v) T1_0 T2_4 T3_9 T4_4 T5_0 suffix2265 = some suffix2857 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_9 T4_4 T5_0 suffix2266 = some suffix2857
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
            · exact ok_root_9_4_0_b0
            · exact ok_root_9_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
            · exact ok_root_9_4_0_b2
            · exact ok_root_9_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_9_4_0_b4
            · exact ok_root_9_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_9_4_0_b6
            · exact ok_root_9_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_9_4_0_b8
            · exact ok_root_9_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
            · exact ok_root_9_4_0_b10
            · exact ok_root_9_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
            · exact ok_root_9_4_0_b12
            · exact ok_root_9_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_9_4_0_b14
            · exact ok_root_9_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_9_4_0_b16
            · exact ok_root_9_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_9_4_0_b18
            · exact ok_root_9_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_9_4_0_b20
            · exact ok_root_9_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
            · exact ok_root_9_4_0_b22
            · exact ok_root_9_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_9_4_0_b24
            · exact ok_root_9_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_9_4_0_b26
            · exact ok_root_9_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_9_4_0_b28
            · exact ok_root_9_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
            · exact ok_root_9_4_0_b30
            · exact ok_root_9_4_0_b31

private theorem ok_root_9_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_1.l suffix2858 = some suffix2871 := by decide +kernel

private theorem ok_root_9_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_1.r suffix2871 = some suffix2874 := by decide +kernel

private theorem ok_root_9_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_1.l suffix2874 = some suffix2879 := by decide +kernel

private theorem ok_root_9_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_1.r suffix2879 = some suffix2881 := by decide +kernel

private theorem ok_root_9_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_1.l suffix2881 = some suffix2886 := by decide +kernel

private theorem ok_root_9_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_1.r suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_9_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_1.l suffix2886 = some suffix2889 := by decide +kernel

private theorem ok_root_9_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_1.r suffix2889 = some suffix2890 := by decide +kernel

private theorem ok_root_9_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_1.l suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_9_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_1.r suffix2891 = some suffix2891 := by decide +kernel

private theorem ok_root_9_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_1.l suffix2891 = some suffix2891 := by decide +kernel

private theorem ok_root_9_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_1.r suffix2891 = some suffix2891 := by decide +kernel

private theorem ok_root_9_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_1.l suffix2891 = some suffix2892 := by decide +kernel

private theorem ok_root_9_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_1.r suffix2892 = some suffix2892 := by decide +kernel

private theorem ok_root_9_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_1.l suffix2892 = some suffix2893 := by decide +kernel

private theorem ok_root_9_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_1.r suffix2893 = some suffix2893 := by decide +kernel

private theorem ok_root_9_4_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.l suffix2894 = some suffix2927 := by decide +kernel

private theorem ok_root_9_4_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.r suffix2927 = some suffix2958 := by decide +kernel

private theorem ok_root_9_4_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.l suffix2958 = some suffix2991 := by decide +kernel

private theorem ok_root_9_4_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.r suffix2991 = some suffix3023 := by decide +kernel

private theorem ok_root_9_4_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.l suffix3023 = some suffix3056 := by decide +kernel

private theorem ok_root_9_4_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.r suffix3056 = some suffix3073 := by decide +kernel

private theorem ok_root_9_4_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.l suffix3073 = some suffix3106 := by decide +kernel

private theorem ok_root_9_4_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.r suffix3106 = some suffix3137 := by decide +kernel

private theorem ok_root_9_4_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.l suffix3137 = some suffix3138 := by decide +kernel

private theorem ok_root_9_4_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.r suffix3138 = some suffix3139 := by decide +kernel

private theorem ok_root_9_4_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.l suffix3139 = some suffix3140 := by decide +kernel

private theorem ok_root_9_4_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.r suffix3140 = some suffix3141 := by decide +kernel

private theorem ok_root_9_4_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.l suffix3141 = some suffix3142 := by decide +kernel

private theorem ok_root_9_4_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.r suffix3142 = some suffix3143 := by decide +kernel

private theorem ok_root_9_4_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.l suffix3143 = some suffix3168 := by decide +kernel

private theorem ok_root_9_4_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.r suffix3168 = some suffix3187 := by decide +kernel

private theorem ok_root_9_4_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.l suffix3187 = some suffix3220 := by decide +kernel

private theorem ok_root_9_4_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.r suffix3220 = some suffix3253 := by decide +kernel

private theorem ok_root_9_4_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.l suffix3253 = some suffix3286 := by decide +kernel

private theorem ok_root_9_4_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.r suffix3286 = some suffix3319 := by decide +kernel

private theorem ok_root_9_4_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.l suffix3319 = some suffix3352 := by decide +kernel

private theorem ok_root_9_4_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.r suffix3352 = some suffix3383 := by decide +kernel

private theorem ok_root_9_4_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.l suffix3383 = some suffix3416 := by decide +kernel

private theorem ok_root_9_4_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.r suffix3416 = some suffix3449 := by decide +kernel

private theorem ok_root_9_4_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.l suffix3449 = some suffix3482 := by decide +kernel

private theorem ok_root_9_4_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.r suffix3482 = some suffix3514 := by decide +kernel

private theorem ok_root_9_4_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.l suffix3514 = some suffix3547 := by decide +kernel

private theorem ok_root_9_4_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.r suffix3547 = some suffix3579 := by decide +kernel

private theorem ok_root_9_4_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.l suffix3579 = some suffix3612 := by decide +kernel

private theorem ok_root_9_4_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.r suffix3612 = some suffix3644 := by decide +kernel

private theorem ok_root_9_4_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.l suffix3644 = some suffix3677 := by decide +kernel

private theorem ok_root_9_4_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.r suffix3677 = some suffix3710 := by decide +kernel

private theorem ok_root_9_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_1.l suffix2893 = some suffix3710 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_4.l T5_1.l suffix2894 = some suffix3710
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3187)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_9_4_1_b16_b0
            · exact ok_root_9_4_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
            · exact ok_root_9_4_1_b16_b2
            · exact ok_root_9_4_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_9_4_1_b16_b4
            · exact ok_root_9_4_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
            · exact ok_root_9_4_1_b16_b6
            · exact ok_root_9_4_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_9_4_1_b16_b8
            · exact ok_root_9_4_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
            · exact ok_root_9_4_1_b16_b10
            · exact ok_root_9_4_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3142)
            · exact ok_root_9_4_1_b16_b12
            · exact ok_root_9_4_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
            · exact ok_root_9_4_1_b16_b14
            · exact ok_root_9_4_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_9_4_1_b16_b16
            · exact ok_root_9_4_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_9_4_1_b16_b18
            · exact ok_root_9_4_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
            · exact ok_root_9_4_1_b16_b20
            · exact ok_root_9_4_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3416)
            · exact ok_root_9_4_1_b16_b22
            · exact ok_root_9_4_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3482)
            · exact ok_root_9_4_1_b16_b24
            · exact ok_root_9_4_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3547)
            · exact ok_root_9_4_1_b16_b26
            · exact ok_root_9_4_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
            · exact ok_root_9_4_1_b16_b28
            · exact ok_root_9_4_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3677)
            · exact ok_root_9_4_1_b16_b30
            · exact ok_root_9_4_1_b16_b31

private theorem ok_root_9_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_1.r suffix3710 = some suffix3793 := by decide +kernel

private theorem ok_root_9_4_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.l suffix3794 = some suffix3810 := by decide +kernel

private theorem ok_root_9_4_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.r suffix3810 = some suffix3830 := by decide +kernel

private theorem ok_root_9_4_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.l suffix3830 = some suffix3830 := by decide +kernel

private theorem ok_root_9_4_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.r suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_9_4_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.l suffix3831 = some suffix3856 := by decide +kernel

private theorem ok_root_9_4_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.r suffix3856 = some suffix3883 := by decide +kernel

private theorem ok_root_9_4_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.l suffix3883 = some suffix3884 := by decide +kernel

private theorem ok_root_9_4_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.r suffix3884 = some suffix3885 := by decide +kernel

private theorem ok_root_9_4_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.l suffix3885 = some suffix3886 := by decide +kernel

private theorem ok_root_9_4_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.r suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_9_4_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.l suffix3887 = some suffix3887 := by decide +kernel

private theorem ok_root_9_4_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.r suffix3887 = some suffix3887 := by decide +kernel

private theorem ok_root_9_4_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.l suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_9_4_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.r suffix3888 = some suffix3898 := by decide +kernel

private theorem ok_root_9_4_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.l suffix3898 = some suffix3899 := by decide +kernel

private theorem ok_root_9_4_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.r suffix3899 = some suffix3900 := by decide +kernel

private theorem ok_root_9_4_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.l suffix3900 = some suffix3932 := by decide +kernel

private theorem ok_root_9_4_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.r suffix3932 = some suffix3965 := by decide +kernel

private theorem ok_root_9_4_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.l suffix3965 = some suffix3966 := by decide +kernel

private theorem ok_root_9_4_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.r suffix3966 = some suffix3967 := by decide +kernel

private theorem ok_root_9_4_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.l suffix3967 = some suffix4000 := by decide +kernel

private theorem ok_root_9_4_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.r suffix4000 = some suffix4033 := by decide +kernel

private theorem ok_root_9_4_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.l suffix4033 = some suffix4034 := by decide +kernel

private theorem ok_root_9_4_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.r suffix4034 = some suffix4055 := by decide +kernel

private theorem ok_root_9_4_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.l suffix4055 = some suffix4056 := by decide +kernel

private theorem ok_root_9_4_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.r suffix4056 = some suffix4057 := by decide +kernel

private theorem ok_root_9_4_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.l suffix4057 = some suffix4058 := by decide +kernel

private theorem ok_root_9_4_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.r suffix4058 = some suffix4059 := by decide +kernel

private theorem ok_root_9_4_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.l suffix4059 = some suffix4091 := by decide +kernel

private theorem ok_root_9_4_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.r suffix4091 = some suffix4124 := by decide +kernel

private theorem ok_root_9_4_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.l suffix4124 = some suffix4125 := by decide +kernel

private theorem ok_root_9_4_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.r suffix4125 = some suffix4126 := by decide +kernel

private theorem ok_root_9_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_1.l suffix3793 = some suffix4126 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_4.r T5_1.l suffix3794 = some suffix4126
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3900)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3810)
            · exact ok_root_9_4_1_b18_b0
            · exact ok_root_9_4_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
            · exact ok_root_9_4_1_b18_b2
            · exact ok_root_9_4_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_9_4_1_b18_b4
            · exact ok_root_9_4_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
            · exact ok_root_9_4_1_b18_b6
            · exact ok_root_9_4_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
            · exact ok_root_9_4_1_b18_b8
            · exact ok_root_9_4_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_9_4_1_b18_b10
            · exact ok_root_9_4_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
            · exact ok_root_9_4_1_b18_b12
            · exact ok_root_9_4_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
            · exact ok_root_9_4_1_b18_b14
            · exact ok_root_9_4_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
            · exact ok_root_9_4_1_b18_b16
            · exact ok_root_9_4_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3966)
            · exact ok_root_9_4_1_b18_b18
            · exact ok_root_9_4_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_9_4_1_b18_b20
            · exact ok_root_9_4_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
            · exact ok_root_9_4_1_b18_b22
            · exact ok_root_9_4_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_9_4_1_b18_b24
            · exact ok_root_9_4_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
            · exact ok_root_9_4_1_b18_b26
            · exact ok_root_9_4_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_9_4_1_b18_b28
            · exact ok_root_9_4_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_9_4_1_b18_b30
            · exact ok_root_9_4_1_b18_b31

private theorem ok_root_9_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_1.r suffix4126 = some suffix4265 := by decide +kernel

private theorem ok_root_9_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_1.l suffix4265 = some suffix4513 := by decide +kernel

private theorem ok_root_9_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_1.r suffix4513 = some suffix4520 := by decide +kernel

private theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_1.l suffix4520 = some suffix4758 := by decide +kernel

private theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_1.r suffix4758 = some suffix4865 := by decide +kernel

private theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_1.l suffix4865 = some suffix4882 := by decide +kernel

private theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_1.r suffix4882 = some suffix4883 := by decide +kernel

private theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_9.l T4_4.r T5_1.l suffix4883 = some suffix4892 := by decide +kernel

private theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_9.l T4_4.r T5_1.r suffix4892 = some suffix4895 := by decide +kernel

private theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_4.r T3_9.r T4_4.l T5_1.l suffix4895 = some suffix4937 := by decide +kernel

private theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_4.r T3_9.r T4_4.l T5_1.r suffix4937 = some suffix4941 := by decide +kernel

private theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_4.r T3_9.r T4_4.r T5_1.l suffix4941 = some suffix4980 := by decide +kernel

private theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_4.r T3_9.r T4_4.r T5_1.r suffix4980 = some suffix4987 := by decide +kernel

private theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_0 T2_4 T3_9 T4_4 T5_1 suffix2857 = some suffix4987 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_9 T4_4 T5_1 suffix2858 = some suffix4987
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4513)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4882)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4892)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4980)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix4987 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix4992 = some suffix4992 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix4992 = some suffix4993 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix2265 = some suffix4993 := by
  have h12 : allH [] run_root_9_4 suffix4993 = some suffix4993 := rfl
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

private theorem ok_root_9_5 : run_root_9 T4_5 suffix4993 = some suffix5021 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix5021 = some suffix5023 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix5023 = some suffix5026 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5026 = some suffix5028 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix5028 = some suffix5029 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix5029 = some suffix5030 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix5030 = some suffix5030 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1655 = some suffix5030 := by
  have h12 : allH [] run_root_9 suffix5030 = some suffix5030 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix5030 = some suffix5085 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix5085 = some suffix5107 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_4.v) T1_0 T2_4 L3 L4 L5 suffix0 = some suffix5107 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_4 L3 L4 L5 hs_0_4 = true := by
  rw [Replay00_04.original]
  exact Replay00_04.checked
#print axioms sub2_0_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
