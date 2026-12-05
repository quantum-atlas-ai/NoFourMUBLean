import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_05
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_5.v).add v.v) T1_1 T2_5 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix23 = some suffix65 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_2.v).add v.v) T1_1 T2_5 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix65 = some suffix65 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix65 = some suffix66 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix66 = some suffix68 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix68 = some suffix70 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix70 = some suffix78 := by decide +kernel

private noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_1 T2_5 T3_2 T4_5 v

private theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix78 = some suffix79 := by decide +kernel

private theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix79 = some suffix80 := by decide +kernel

private theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix80 = some suffix81 := by decide +kernel

private theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix81 = some suffix146 := by decide +kernel

private theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.l suffix147 = some suffix151 := by decide +kernel

private theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.r suffix151 = some suffix151 := by decide +kernel

private theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.l suffix151 = some suffix152 := by decide +kernel

private theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.r suffix152 = some suffix153 := by decide +kernel

private theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.l suffix153 = some suffix156 := by decide +kernel

private theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.r suffix156 = some suffix156 := by decide +kernel

private theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.l suffix156 = some suffix157 := by decide +kernel

private theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.r suffix157 = some suffix158 := by decide +kernel

private theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.l suffix158 = some suffix316 := by decide +kernel

private theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.r suffix316 = some suffix353 := by decide +kernel

private theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.l suffix353 = some suffix525 := by decide +kernel

private theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.r suffix525 = some suffix602 := by decide +kernel

private theorem ok_root_2_5_4_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix603 = some suffix604 := by decide +kernel

private theorem ok_root_2_5_4_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_2_5_4_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix605 = some suffix622 := by decide +kernel

private theorem ok_root_2_5_4_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix622 = some suffix647 := by decide +kernel

private theorem ok_root_2_5_4_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix647 = some suffix648 := by decide +kernel

private theorem ok_root_2_5_4_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix648 = some suffix649 := by decide +kernel

private theorem ok_root_2_5_4_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix649 = some suffix655 := by decide +kernel

private theorem ok_root_2_5_4_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix655 = some suffix669 := by decide +kernel

private theorem ok_root_2_5_4_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_2_5_4_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix670 = some suffix695 := by decide +kernel

private theorem ok_root_2_5_4_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix695 = some suffix728 := by decide +kernel

private theorem ok_root_2_5_4_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix728 = some suffix761 := by decide +kernel

private theorem ok_root_2_5_4_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix761 = some suffix762 := by decide +kernel

private theorem ok_root_2_5_4_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix762 = some suffix778 := by decide +kernel

private theorem ok_root_2_5_4_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix778 = some suffix805 := by decide +kernel

private theorem ok_root_2_5_4_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix805 = some suffix838 := by decide +kernel

private theorem ok_root_2_5_4_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix838 = some suffix838 := by decide +kernel

private theorem ok_root_2_5_4_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix838 = some suffix838 := by decide +kernel

private theorem ok_root_2_5_4_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix838 = some suffix839 := by decide +kernel

private theorem ok_root_2_5_4_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix839 = some suffix840 := by decide +kernel

private theorem ok_root_2_5_4_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_2_5_4_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix840 = some suffix840 := by decide +kernel

private theorem ok_root_2_5_4_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix840 = some suffix841 := by decide +kernel

private theorem ok_root_2_5_4_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix841 = some suffix842 := by decide +kernel

private theorem ok_root_2_5_4_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix842 = some suffix843 := by decide +kernel

private theorem ok_root_2_5_4_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix843 = some suffix844 := by decide +kernel

private theorem ok_root_2_5_4_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix844 = some suffix845 := by decide +kernel

private theorem ok_root_2_5_4_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix845 = some suffix872 := by decide +kernel

private theorem ok_root_2_5_4_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_2_5_4_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix873 = some suffix874 := by decide +kernel

private theorem ok_root_2_5_4_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix874 = some suffix875 := by decide +kernel

private theorem ok_root_2_5_4_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix875 = some suffix895 := by decide +kernel

private theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.l suffix602 = some suffix895 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.l suffix603 = some suffix895
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_2_5_4_b12_b0
            · exact ok_root_2_5_4_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_2_5_4_b12_b2
            · exact ok_root_2_5_4_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_2_5_4_b12_b4
            · exact ok_root_2_5_4_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_2_5_4_b12_b6
            · exact ok_root_2_5_4_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_2_5_4_b12_b8
            · exact ok_root_2_5_4_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_5_4_b12_b10
            · exact ok_root_2_5_4_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_2_5_4_b12_b12
            · exact ok_root_2_5_4_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_5_4_b12_b14
            · exact ok_root_2_5_4_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_2_5_4_b12_b16
            · exact ok_root_2_5_4_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_2_5_4_b12_b18
            · exact ok_root_2_5_4_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_5_4_b12_b20
            · exact ok_root_2_5_4_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
            · exact ok_root_2_5_4_b12_b22
            · exact ok_root_2_5_4_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_2_5_4_b12_b24
            · exact ok_root_2_5_4_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_2_5_4_b12_b26
            · exact ok_root_2_5_4_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_2_5_4_b12_b28
            · exact ok_root_2_5_4_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_2_5_4_b12_b30
            · exact ok_root_2_5_4_b12_b31

private theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.r suffix895 = some suffix1021 := by decide +kernel

private theorem ok_root_2_5_4_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1022 = some suffix1023 := by decide +kernel

private theorem ok_root_2_5_4_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1023 = some suffix1024 := by decide +kernel

private theorem ok_root_2_5_4_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.l suffix1024 = some suffix1025 := by decide +kernel

private theorem ok_root_2_5_4_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.r suffix1025 = some suffix1026 := by decide +kernel

private theorem ok_root_2_5_4_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.l suffix1026 = some suffix1027 := by decide +kernel

private theorem ok_root_2_5_4_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.r suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_2_5_4_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.l suffix1028 = some suffix1029 := by decide +kernel

private theorem ok_root_2_5_4_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.r suffix1029 = some suffix1030 := by decide +kernel

private theorem ok_root_2_5_4_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.l suffix1030 = some suffix1063 := by decide +kernel

private theorem ok_root_2_5_4_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.r suffix1063 = some suffix1096 := by decide +kernel

private theorem ok_root_2_5_4_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.l suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_2_5_4_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.r suffix1097 = some suffix1130 := by decide +kernel

private theorem ok_root_2_5_4_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.l suffix1130 = some suffix1161 := by decide +kernel

private theorem ok_root_2_5_4_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.r suffix1161 = some suffix1194 := by decide +kernel

private theorem ok_root_2_5_4_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.l suffix1194 = some suffix1195 := by decide +kernel

private theorem ok_root_2_5_4_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.r suffix1195 = some suffix1226 := by decide +kernel

private theorem ok_root_2_5_4_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1226 = some suffix1227 := by decide +kernel

private theorem ok_root_2_5_4_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1227 = some suffix1228 := by decide +kernel

private theorem ok_root_2_5_4_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.l suffix1228 = some suffix1229 := by decide +kernel

private theorem ok_root_2_5_4_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.r suffix1229 = some suffix1230 := by decide +kernel

private theorem ok_root_2_5_4_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.l suffix1230 = some suffix1231 := by decide +kernel

private theorem ok_root_2_5_4_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.r suffix1231 = some suffix1232 := by decide +kernel

private theorem ok_root_2_5_4_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_2_5_4_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.r suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_2_5_4_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.l suffix1234 = some suffix1267 := by decide +kernel

private theorem ok_root_2_5_4_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.r suffix1267 = some suffix1300 := by decide +kernel

private theorem ok_root_2_5_4_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.l suffix1300 = some suffix1301 := by decide +kernel

private theorem ok_root_2_5_4_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.r suffix1301 = some suffix1334 := by decide +kernel

private theorem ok_root_2_5_4_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.l suffix1334 = some suffix1363 := by decide +kernel

private theorem ok_root_2_5_4_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.r suffix1363 = some suffix1396 := by decide +kernel

private theorem ok_root_2_5_4_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.l suffix1396 = some suffix1397 := by decide +kernel

private theorem ok_root_2_5_4_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.r suffix1397 = some suffix1430 := by decide +kernel

private theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.r T4_5.r T5_4.l suffix1021 = some suffix1430 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_2.r T4_5.r T5_4.l suffix1022 = some suffix1430
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_2_5_4_b14_b0
            · exact ok_root_2_5_4_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1025)
            · exact ok_root_2_5_4_b14_b2
            · exact ok_root_2_5_4_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
            · exact ok_root_2_5_4_b14_b4
            · exact ok_root_2_5_4_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1029)
            · exact ok_root_2_5_4_b14_b6
            · exact ok_root_2_5_4_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
            · exact ok_root_2_5_4_b14_b8
            · exact ok_root_2_5_4_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_2_5_4_b14_b10
            · exact ok_root_2_5_4_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_2_5_4_b14_b12
            · exact ok_root_2_5_4_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
            · exact ok_root_2_5_4_b14_b14
            · exact ok_root_2_5_4_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_5_4_b14_b16
            · exact ok_root_2_5_4_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
            · exact ok_root_2_5_4_b14_b18
            · exact ok_root_2_5_4_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1231)
            · exact ok_root_2_5_4_b14_b20
            · exact ok_root_2_5_4_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_2_5_4_b14_b22
            · exact ok_root_2_5_4_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
            · exact ok_root_2_5_4_b14_b24
            · exact ok_root_2_5_4_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
            · exact ok_root_2_5_4_b14_b26
            · exact ok_root_2_5_4_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_2_5_4_b14_b28
            · exact ok_root_2_5_4_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
            · exact ok_root_2_5_4_b14_b30
            · exact ok_root_2_5_4_b14_b31

private theorem ok_root_2_5_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix1431 = some suffix1432 := by decide +kernel

private theorem ok_root_2_5_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix1432 = some suffix1433 := by decide +kernel

private theorem ok_root_2_5_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix1433 = some suffix1434 := by decide +kernel

private theorem ok_root_2_5_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix1434 = some suffix1434 := by decide +kernel

private theorem ok_root_2_5_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix1434 = some suffix1435 := by decide +kernel

private theorem ok_root_2_5_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix1435 = some suffix1436 := by decide +kernel

private theorem ok_root_2_5_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix1436 = some suffix1437 := by decide +kernel

private theorem ok_root_2_5_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix1437 = some suffix1437 := by decide +kernel

private theorem ok_root_2_5_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix1437 = some suffix1470 := by decide +kernel

private theorem ok_root_2_5_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix1470 = some suffix1471 := by decide +kernel

private theorem ok_root_2_5_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix1471 = some suffix1502 := by decide +kernel

private theorem ok_root_2_5_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix1502 = some suffix1503 := by decide +kernel

private theorem ok_root_2_5_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix1503 = some suffix1536 := by decide +kernel

private theorem ok_root_2_5_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_2_5_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix1537 = some suffix1570 := by decide +kernel

private theorem ok_root_2_5_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix1570 = some suffix1571 := by decide +kernel

private theorem ok_root_2_5_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.r.l suffix1571 = some suffix1572 := by decide +kernel

private theorem ok_root_2_5_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.r.r suffix1572 = some suffix1572 := by decide +kernel

private theorem ok_root_2_5_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_4.r.l suffix1572 = some suffix1573 := by decide +kernel

private theorem ok_root_2_5_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_4.r.r suffix1573 = some suffix1573 := by decide +kernel

private theorem ok_root_2_5_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_4.r.l suffix1573 = some suffix1574 := by decide +kernel

private theorem ok_root_2_5_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_4.r.r suffix1574 = some suffix1574 := by decide +kernel

private theorem ok_root_2_5_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_4.r.l suffix1574 = some suffix1575 := by decide +kernel

private theorem ok_root_2_5_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_4.r.r suffix1575 = some suffix1575 := by decide +kernel

private theorem ok_root_2_5_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_4.r.l suffix1575 = some suffix1606 := by decide +kernel

private theorem ok_root_2_5_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_4.r.r suffix1606 = some suffix1607 := by decide +kernel

private theorem ok_root_2_5_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_4.r.l suffix1607 = some suffix1632 := by decide +kernel

private theorem ok_root_2_5_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_4.r.r suffix1632 = some suffix1633 := by decide +kernel

private theorem ok_root_2_5_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_4.r.l suffix1633 = some suffix1666 := by decide +kernel

private theorem ok_root_2_5_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_4.r.r suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_2_5_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_4.r.l suffix1667 = some suffix1700 := by decide +kernel

private theorem ok_root_2_5_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_4.r.r suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.r T4_5.r T5_4.r suffix1430 = some suffix1701 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_2.r T4_5.r T5_4.r suffix1431 = some suffix1701
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1432)
            · exact ok_root_2_5_4_b15_b0
            · exact ok_root_2_5_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
            · exact ok_root_2_5_4_b15_b2
            · exact ok_root_2_5_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
            · exact ok_root_2_5_4_b15_b4
            · exact ok_root_2_5_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
            · exact ok_root_2_5_4_b15_b6
            · exact ok_root_2_5_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_2_5_4_b15_b8
            · exact ok_root_2_5_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
            · exact ok_root_2_5_4_b15_b10
            · exact ok_root_2_5_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_2_5_4_b15_b12
            · exact ok_root_2_5_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1570)
            · exact ok_root_2_5_4_b15_b14
            · exact ok_root_2_5_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_5_4_b15_b16
            · exact ok_root_2_5_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_2_5_4_b15_b18
            · exact ok_root_2_5_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_2_5_4_b15_b20
            · exact ok_root_2_5_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
            · exact ok_root_2_5_4_b15_b22
            · exact ok_root_2_5_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
            · exact ok_root_2_5_4_b15_b24
            · exact ok_root_2_5_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
            · exact ok_root_2_5_4_b15_b26
            · exact ok_root_2_5_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_2_5_4_b15_b28
            · exact ok_root_2_5_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
            · exact ok_root_2_5_4_b15_b30
            · exact ok_root_2_5_4_b15_b31

private theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_2.l T4_5.l T5_4.l suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_2.l T4_5.l T5_4.r suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_2.l T4_5.r T5_4.l suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_2.l T4_5.r T5_4.r suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_2.r T4_5.l T5_4.l suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_2.r T4_5.l T5_4.r suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_2.r T4_5.r T5_4.l suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_2.r T4_5.r T5_4.r suffix1702 = some suffix1702 := by decide +kernel

private theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_2.l T4_5.l T5_4.l suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_2.l T4_5.l T5_4.r suffix1703 = some suffix1703 := by decide +kernel

private theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_2.l T4_5.r T5_4.l suffix1703 = some suffix1708 := by decide +kernel

private theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_2.l T4_5.r T5_4.r suffix1708 = some suffix1710 := by decide +kernel

private theorem ok_root_2_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_2.r T4_5.l T5_4.l suffix1710 = some suffix1715 := by decide +kernel

private theorem ok_root_2_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_2.r T4_5.l T5_4.r suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_2_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_2.r T4_5.r T5_4.l suffix1716 = some suffix1754 := by decide +kernel

private theorem ok_root_2_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_2.r T4_5.r T5_4.r suffix1754 = some suffix1766 := by decide +kernel

private theorem ok_root_2_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_2.v).add T4_5.v).add T5_4.v) T1_1 T2_5 T3_2 T4_5 T5_4 suffix146 = some suffix1766 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_5 T3_2 T4_5 T5_4 suffix147 = some suffix1766
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix151)
            · exact ok_root_2_5_4_b0
            · exact ok_root_2_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_5_4_b2
            · exact ok_root_2_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
            · exact ok_root_2_5_4_b4
            · exact ok_root_2_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_5_4_b6
            · exact ok_root_2_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix316)
            · exact ok_root_2_5_4_b8
            · exact ok_root_2_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_2_5_4_b10
            · exact ok_root_2_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_2_5_4_b12
            · exact ok_root_2_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_2_5_4_b14
            · exact ok_root_2_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_5_4_b16
            · exact ok_root_2_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_5_4_b18
            · exact ok_root_2_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_5_4_b20
            · exact ok_root_2_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_2_5_4_b22
            · exact ok_root_2_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_2_5_4_b24
            · exact ok_root_2_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_2_5_4_b26
            · exact ok_root_2_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
            · exact ok_root_2_5_4_b28
            · exact ok_root_2_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_2_5_4_b30
            · exact ok_root_2_5_4_b31

private theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix1766 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix78 = some suffix1771 := by
  have h12 : allH [] run_root_2_5 suffix1771 = some suffix1771 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1771 = some suffix1812 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1812 = some suffix1812 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1812 = some suffix1812 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1812 = some suffix1812 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1812 = some suffix1813 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1813 = some suffix1816 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix65 = some suffix1816 := by
  have h12 : allH [] run_root_2 suffix1816 = some suffix1816 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add v.v) T1_1 T2_5 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1816 = some suffix1825 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1825 = some suffix1825 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1825 = some suffix1826 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1827 = some suffix1829 := by decide +kernel

private noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add T4_5.v).add v.v) T1_1 T2_5 T3_3 T4_5 v

private theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix1829 = some suffix1829 := by decide +kernel

private theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix1829 = some suffix1829 := by decide +kernel

private theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix1829 = some suffix1829 := by decide +kernel

private theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix1829 = some suffix1833 := by decide +kernel

private theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.l suffix1834 = some suffix1834 := by decide +kernel

private theorem ok_root_3_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.r suffix1834 = some suffix1834 := by decide +kernel

private theorem ok_root_3_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.l suffix1834 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.r suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.l suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.r suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.l suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.r suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_3_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.l suffix1835 = some suffix1880 := by decide +kernel

private theorem ok_root_3_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.r suffix1880 = some suffix1916 := by decide +kernel

private theorem ok_root_3_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.l suffix1916 = some suffix2067 := by decide +kernel

private theorem ok_root_3_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.r suffix2067 = some suffix2233 := by decide +kernel

private theorem ok_root_3_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.l suffix2233 = some suffix2233 := by decide +kernel

private theorem ok_root_3_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.r suffix2233 = some suffix2234 := by decide +kernel

private theorem ok_root_3_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.l suffix2234 = some suffix2235 := by decide +kernel

private theorem ok_root_3_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.r suffix2235 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.l suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.r suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.l suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.r suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.l suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.r suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.l suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.r suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.l suffix2239 = some suffix2241 := by decide +kernel

private theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.r suffix2241 = some suffix2242 := by decide +kernel

private theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.l suffix2242 = some suffix2256 := by decide +kernel

private theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.r suffix2256 = some suffix2271 := by decide +kernel

private theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.l suffix2271 = some suffix2271 := by decide +kernel

private theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.r suffix2271 = some suffix2271 := by decide +kernel

private theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.l suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.r suffix2272 = some suffix2275 := by decide +kernel

private theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_1 T2_5 T3_3 T4_5 T5_4 suffix1833 = some suffix2275 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_5 T3_3 T4_5 T5_4 suffix1834 = some suffix2275
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2241)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

private theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix2275 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix2280 = some suffix2280 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1829 = some suffix2280 := by
  have h12 : allH [] run_root_3_5 suffix2280 = some suffix2280 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2280 = some suffix2319 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2320 = some suffix2320 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2320 = some suffix2320 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2320 = some suffix2327 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2327 = some suffix2438 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1816 = some suffix2438 := by
  have h12 : allH [] run_root_3 suffix2438 = some suffix2438 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add v.v) T1_1 T2_5 T3_4 v L5

private noncomputable def run_root_4_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_0.v).add v.v) T1_1 T2_5 T3_4 T4_0 v

private theorem ok_root_4_0_0 : run_root_4_0 T5_0 suffix2438 = some suffix2438 := by decide +kernel

private theorem ok_root_4_0_1 : run_root_4_0 T5_1 suffix2438 = some suffix2439 := by decide +kernel

private theorem ok_root_4_0_2 : run_root_4_0 T5_2 suffix2439 = some suffix2541 := by decide +kernel

private theorem ok_root_4_0_3 : run_root_4_0 T5_3 suffix2541 = some suffix2722 := by decide +kernel

private theorem ok_root_4_0_4 : run_root_4_0 T5_4 suffix2722 = some suffix2726 := by decide +kernel

private theorem ok_root_4_0_5 : run_root_4_0 T5_5 suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_6 : run_root_4_0 T5_6 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_7 : run_root_4_0 T5_7 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_8 : run_root_4_0 T5_8 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_9 : run_root_4_0 T5_9 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_10 : run_root_4_0 T5_10 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0_11 : run_root_4_0 T5_11 suffix2727 = some suffix2727 := by decide +kernel

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2438 = some suffix2727 := by
  have h12 : allH [] run_root_4_0 suffix2727 = some suffix2727 := rfl
  have h11 := prepend (f := run_root_4_0) ok_root_4_0_11 h12
  have h10 := prepend (f := run_root_4_0) ok_root_4_0_10 h11
  have h9 := prepend (f := run_root_4_0) ok_root_4_0_9 h10
  have h8 := prepend (f := run_root_4_0) ok_root_4_0_8 h9
  have h7 := prepend (f := run_root_4_0) ok_root_4_0_7 h8
  have h6 := prepend (f := run_root_4_0) ok_root_4_0_6 h7
  have h5 := prepend (f := run_root_4_0) ok_root_4_0_5 h6
  have h4 := prepend (f := run_root_4_0) ok_root_4_0_4 h5
  have h3 := prepend (f := run_root_4_0) ok_root_4_0_3 h4
  have h2 := prepend (f := run_root_4_0) ok_root_4_0_2 h3
  have h1 := prepend (f := run_root_4_0) ok_root_4_0_1 h2
  have h0 := prepend (f := run_root_4_0) ok_root_4_0_0 h1
  exact h0

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2727 = some suffix2732 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2732 = some suffix2734 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2734 = some suffix2734 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2734 = some suffix2734 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2734 = some suffix2735 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2735 = some suffix2738 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2738 = some suffix2740 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix2741 = some suffix2743 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2743 = some suffix2794 := by decide +kernel

private noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_11.v).add v.v) T1_1 T2_5 T3_4 T4_11 v

private theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix2794 = some suffix2794 := by decide +kernel

private theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix2794 = some suffix2803 := by decide +kernel

private theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.l suffix2804 = some suffix2903 := by decide +kernel

private theorem ok_root_4_11_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix2904 = some suffix2905 := by decide +kernel

private theorem ok_root_4_11_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix2905 = some suffix2906 := by decide +kernel

private theorem ok_root_4_11_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix2906 = some suffix2907 := by decide +kernel

private theorem ok_root_4_11_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix2907 = some suffix2908 := by decide +kernel

private theorem ok_root_4_11_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix2908 = some suffix2909 := by decide +kernel

private theorem ok_root_4_11_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix2909 = some suffix2910 := by decide +kernel

private theorem ok_root_4_11_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix2910 = some suffix2931 := by decide +kernel

private theorem ok_root_4_11_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix2931 = some suffix2955 := by decide +kernel

private theorem ok_root_4_11_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix2955 = some suffix2956 := by decide +kernel

private theorem ok_root_4_11_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix2956 = some suffix2957 := by decide +kernel

private theorem ok_root_4_11_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix2957 = some suffix2990 := by decide +kernel

private theorem ok_root_4_11_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix2990 = some suffix3022 := by decide +kernel

private theorem ok_root_4_11_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix3022 = some suffix3055 := by decide +kernel

private theorem ok_root_4_11_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix3055 = some suffix3082 := by decide +kernel

private theorem ok_root_4_11_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix3082 = some suffix3115 := by decide +kernel

private theorem ok_root_4_11_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix3115 = some suffix3148 := by decide +kernel

private theorem ok_root_4_11_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_4_11_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix3149 = some suffix3149 := by decide +kernel

private theorem ok_root_4_11_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_4_11_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix3150 = some suffix3151 := by decide +kernel

private theorem ok_root_4_11_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix3151 = some suffix3152 := by decide +kernel

private theorem ok_root_4_11_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix3152 = some suffix3153 := by decide +kernel

private theorem ok_root_4_11_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix3153 = some suffix3154 := by decide +kernel

private theorem ok_root_4_11_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix3154 = some suffix3155 := by decide +kernel

private theorem ok_root_4_11_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix3155 = some suffix3156 := by decide +kernel

private theorem ok_root_4_11_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix3156 = some suffix3157 := by decide +kernel

private theorem ok_root_4_11_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix3157 = some suffix3158 := by decide +kernel

private theorem ok_root_4_11_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix3158 = some suffix3159 := by decide +kernel

private theorem ok_root_4_11_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix3159 = some suffix3160 := by decide +kernel

private theorem ok_root_4_11_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix3160 = some suffix3161 := by decide +kernel

private theorem ok_root_4_11_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix3161 = some suffix3184 := by decide +kernel

private theorem ok_root_4_11_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix3184 = some suffix3213 := by decide +kernel

private theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.r suffix2903 = some suffix3213 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.r suffix2904 = some suffix3213
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2905)
            · exact ok_root_4_11_2_b1_b0
            · exact ok_root_4_11_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_4_11_2_b1_b2
            · exact ok_root_4_11_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2909)
            · exact ok_root_4_11_2_b1_b4
            · exact ok_root_4_11_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_4_11_2_b1_b6
            · exact ok_root_4_11_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_4_11_2_b1_b8
            · exact ok_root_4_11_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_4_11_2_b1_b10
            · exact ok_root_4_11_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_4_11_2_b1_b12
            · exact ok_root_4_11_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_4_11_2_b1_b14
            · exact ok_root_4_11_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_4_11_2_b1_b16
            · exact ok_root_4_11_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_4_11_2_b1_b18
            · exact ok_root_4_11_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
            · exact ok_root_4_11_2_b1_b20
            · exact ok_root_4_11_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_4_11_2_b1_b22
            · exact ok_root_4_11_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
            · exact ok_root_4_11_2_b1_b24
            · exact ok_root_4_11_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_4_11_2_b1_b26
            · exact ok_root_4_11_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
            · exact ok_root_4_11_2_b1_b28
            · exact ok_root_4_11_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_4_11_2_b1_b30
            · exact ok_root_4_11_2_b1_b31

private theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.l suffix3213 = some suffix3248 := by decide +kernel

private theorem ok_root_4_11_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.r suffix3248 = some suffix3485 := by decide +kernel

private theorem ok_root_4_11_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.l suffix3485 = some suffix3500 := by decide +kernel

private theorem ok_root_4_11_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.r suffix3500 = some suffix3636 := by decide +kernel

private theorem ok_root_4_11_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.l suffix3636 = some suffix3645 := by decide +kernel

private theorem ok_root_4_11_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.r suffix3645 = some suffix3764 := by decide +kernel

private theorem ok_root_4_11_2_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix3765 = some suffix3766 := by decide +kernel

private theorem ok_root_4_11_2_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix3766 = some suffix3767 := by decide +kernel

private theorem ok_root_4_11_2_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix3767 = some suffix3786 := by decide +kernel

private theorem ok_root_4_11_2_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix3786 = some suffix3819 := by decide +kernel

private theorem ok_root_4_11_2_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix3819 = some suffix3826 := by decide +kernel

private theorem ok_root_4_11_2_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix3826 = some suffix3857 := by decide +kernel

private theorem ok_root_4_11_2_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix3857 = some suffix3874 := by decide +kernel

private theorem ok_root_4_11_2_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix3874 = some suffix3907 := by decide +kernel

private theorem ok_root_4_11_2_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix3907 = some suffix3908 := by decide +kernel

private theorem ok_root_4_11_2_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix3908 = some suffix3909 := by decide +kernel

private theorem ok_root_4_11_2_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l suffix3909 = some suffix3922 := by decide +kernel

private theorem ok_root_4_11_2_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r suffix3922 = some suffix3954 := by decide +kernel

private theorem ok_root_4_11_2_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l suffix3954 = some suffix3960 := by decide +kernel

private theorem ok_root_4_11_2_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r suffix3960 = some suffix3987 := by decide +kernel

private theorem ok_root_4_11_2_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l suffix3987 = some suffix4008 := by decide +kernel

private theorem ok_root_4_11_2_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r suffix4008 = some suffix4041 := by decide +kernel

private theorem ok_root_4_11_2_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix4041 = some suffix4041 := by decide +kernel

private theorem ok_root_4_11_2_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix4041 = some suffix4042 := by decide +kernel

private theorem ok_root_4_11_2_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix4042 = some suffix4043 := by decide +kernel

private theorem ok_root_4_11_2_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix4043 = some suffix4044 := by decide +kernel

private theorem ok_root_4_11_2_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix4044 = some suffix4044 := by decide +kernel

private theorem ok_root_4_11_2_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_4_11_2_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix4045 = some suffix4046 := by decide +kernel

private theorem ok_root_4_11_2_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix4046 = some suffix4065 := by decide +kernel

private theorem ok_root_4_11_2_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix4065 = some suffix4065 := by decide +kernel

private theorem ok_root_4_11_2_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix4065 = some suffix4066 := by decide +kernel

private theorem ok_root_4_11_2_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l suffix4066 = some suffix4067 := by decide +kernel

private theorem ok_root_4_11_2_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_4_11_2_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l suffix4068 = some suffix4068 := by decide +kernel

private theorem ok_root_4_11_2_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r suffix4068 = some suffix4069 := by decide +kernel

private theorem ok_root_4_11_2_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l suffix4069 = some suffix4070 := by decide +kernel

private theorem ok_root_4_11_2_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r suffix4070 = some suffix4090 := by decide +kernel

private theorem ok_root_4_11_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.r T3_4.l T4_11.l T5_2.l suffix3764 = some suffix4090 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.l T4_11.l T5_2.l suffix3765 = some suffix4090
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4041)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
            · exact ok_root_4_11_2_b8_b0
            · exact ok_root_4_11_2_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
            · exact ok_root_4_11_2_b8_b2
            · exact ok_root_4_11_2_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_4_11_2_b8_b4
            · exact ok_root_4_11_2_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3874)
            · exact ok_root_4_11_2_b8_b6
            · exact ok_root_4_11_2_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_4_11_2_b8_b8
            · exact ok_root_4_11_2_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_4_11_2_b8_b10
            · exact ok_root_4_11_2_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3960)
            · exact ok_root_4_11_2_b8_b12
            · exact ok_root_4_11_2_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_4_11_2_b8_b14
            · exact ok_root_4_11_2_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4041)
            · exact ok_root_4_11_2_b8_b16
            · exact ok_root_4_11_2_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_4_11_2_b8_b18
            · exact ok_root_4_11_2_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
            · exact ok_root_4_11_2_b8_b20
            · exact ok_root_4_11_2_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_4_11_2_b8_b22
            · exact ok_root_4_11_2_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_4_11_2_b8_b24
            · exact ok_root_4_11_2_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
            · exact ok_root_4_11_2_b8_b26
            · exact ok_root_4_11_2_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
            · exact ok_root_4_11_2_b8_b28
            · exact ok_root_4_11_2_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_4_11_2_b8_b30
            · exact ok_root_4_11_2_b8_b31

private theorem ok_root_4_11_2_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.l suffix4091 = some suffix4092 := by decide +kernel

private theorem ok_root_4_11_2_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.r suffix4092 = some suffix4093 := by decide +kernel

private theorem ok_root_4_11_2_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.l suffix4093 = some suffix4126 := by decide +kernel

private theorem ok_root_4_11_2_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.r suffix4126 = some suffix4159 := by decide +kernel

private theorem ok_root_4_11_2_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.l suffix4159 = some suffix4192 := by decide +kernel

private theorem ok_root_4_11_2_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.r suffix4192 = some suffix4225 := by decide +kernel

private theorem ok_root_4_11_2_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.l suffix4225 = some suffix4258 := by decide +kernel

private theorem ok_root_4_11_2_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.r suffix4258 = some suffix4291 := by decide +kernel

private theorem ok_root_4_11_2_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.l suffix4291 = some suffix4292 := by decide +kernel

private theorem ok_root_4_11_2_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.r suffix4292 = some suffix4293 := by decide +kernel

private theorem ok_root_4_11_2_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.l suffix4293 = some suffix4326 := by decide +kernel

private theorem ok_root_4_11_2_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.r suffix4326 = some suffix4359 := by decide +kernel

private theorem ok_root_4_11_2_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.l suffix4359 = some suffix4392 := by decide +kernel

private theorem ok_root_4_11_2_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.r suffix4392 = some suffix4424 := by decide +kernel

private theorem ok_root_4_11_2_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.l suffix4424 = some suffix4457 := by decide +kernel

private theorem ok_root_4_11_2_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.r suffix4457 = some suffix4490 := by decide +kernel

private theorem ok_root_4_11_2_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.l suffix4490 = some suffix4491 := by decide +kernel

private theorem ok_root_4_11_2_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.r.r suffix4491 = some suffix4492 := by decide +kernel

private theorem ok_root_4_11_2_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.l suffix4492 = some suffix4522 := by decide +kernel

private theorem ok_root_4_11_2_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.r.r suffix4522 = some suffix4523 := by decide +kernel

private theorem ok_root_4_11_2_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.l suffix4523 = some suffix4524 := by decide +kernel

private theorem ok_root_4_11_2_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.r.r suffix4524 = some suffix4525 := by decide +kernel

private theorem ok_root_4_11_2_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.l suffix4525 = some suffix4558 := by decide +kernel

private theorem ok_root_4_11_2_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.r.r suffix4558 = some suffix4591 := by decide +kernel

private theorem ok_root_4_11_2_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.l suffix4591 = some suffix4592 := by decide +kernel

private theorem ok_root_4_11_2_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.r.r suffix4592 = some suffix4593 := by decide +kernel

private theorem ok_root_4_11_2_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.l suffix4593 = some suffix4621 := by decide +kernel

private theorem ok_root_4_11_2_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.r T5_2.r.r suffix4621 = some suffix4622 := by decide +kernel

private theorem ok_root_4_11_2_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.l suffix4622 = some suffix4623 := by decide +kernel

private theorem ok_root_4_11_2_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.l T5_2.r.r suffix4623 = some suffix4624 := by decide +kernel

private theorem ok_root_4_11_2_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.l suffix4624 = some suffix4657 := by decide +kernel

private theorem ok_root_4_11_2_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.l.r T5_2.r.r suffix4657 = some suffix4690 := by decide +kernel

private theorem ok_root_4_11_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.r T3_4.l T4_11.l T5_2.r suffix4090 = some suffix4690 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.l T4_11.l T5_2.r suffix4091 = some suffix4690
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
            · exact ok_root_4_11_2_b9_b0
            · exact ok_root_4_11_2_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_4_11_2_b9_b2
            · exact ok_root_4_11_2_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
            · exact ok_root_4_11_2_b9_b4
            · exact ok_root_4_11_2_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_4_11_2_b9_b6
            · exact ok_root_4_11_2_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_4_11_2_b9_b8
            · exact ok_root_4_11_2_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_4_11_2_b9_b10
            · exact ok_root_4_11_2_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
            · exact ok_root_4_11_2_b9_b12
            · exact ok_root_4_11_2_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4457)
            · exact ok_root_4_11_2_b9_b14
            · exact ok_root_4_11_2_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
            · exact ok_root_4_11_2_b9_b16
            · exact ok_root_4_11_2_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4522)
            · exact ok_root_4_11_2_b9_b18
            · exact ok_root_4_11_2_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4524)
            · exact ok_root_4_11_2_b9_b20
            · exact ok_root_4_11_2_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4558)
            · exact ok_root_4_11_2_b9_b22
            · exact ok_root_4_11_2_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_4_11_2_b9_b24
            · exact ok_root_4_11_2_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_4_11_2_b9_b26
            · exact ok_root_4_11_2_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
            · exact ok_root_4_11_2_b9_b28
            · exact ok_root_4_11_2_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4657)
            · exact ok_root_4_11_2_b9_b30
            · exact ok_root_4_11_2_b9_b31

private theorem ok_root_4_11_2_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.l.l suffix4691 = some suffix4692 := by decide +kernel

private theorem ok_root_4_11_2_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.l.r suffix4692 = some suffix4724 := by decide +kernel

private theorem ok_root_4_11_2_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.l.l suffix4724 = some suffix4724 := by decide +kernel

private theorem ok_root_4_11_2_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.l.r suffix4724 = some suffix4725 := by decide +kernel

private theorem ok_root_4_11_2_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.l.l suffix4725 = some suffix4734 := by decide +kernel

private theorem ok_root_4_11_2_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.l.r suffix4734 = some suffix4767 := by decide +kernel

private theorem ok_root_4_11_2_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.l.l suffix4767 = some suffix4767 := by decide +kernel

private theorem ok_root_4_11_2_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.l.r suffix4767 = some suffix4780 := by decide +kernel

private theorem ok_root_4_11_2_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.l.l suffix4780 = some suffix4781 := by decide +kernel

private theorem ok_root_4_11_2_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.l.r suffix4781 = some suffix4814 := by decide +kernel

private theorem ok_root_4_11_2_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.l.l suffix4814 = some suffix4815 := by decide +kernel

private theorem ok_root_4_11_2_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.l.r suffix4815 = some suffix4816 := by decide +kernel

private theorem ok_root_4_11_2_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.l.l suffix4816 = some suffix4834 := by decide +kernel

private theorem ok_root_4_11_2_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.l.r suffix4834 = some suffix4867 := by decide +kernel

private theorem ok_root_4_11_2_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.l.l suffix4867 = some suffix4868 := by decide +kernel

private theorem ok_root_4_11_2_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.l.r suffix4868 = some suffix4893 := by decide +kernel

private theorem ok_root_4_11_2_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.l.l suffix4893 = some suffix4894 := by decide +kernel

private theorem ok_root_4_11_2_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.l.r suffix4894 = some suffix4909 := by decide +kernel

private theorem ok_root_4_11_2_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.l.l suffix4909 = some suffix4909 := by decide +kernel

private theorem ok_root_4_11_2_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.l.r suffix4909 = some suffix4911 := by decide +kernel

private theorem ok_root_4_11_2_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.l.l suffix4911 = some suffix4912 := by decide +kernel

private theorem ok_root_4_11_2_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.l.r suffix4912 = some suffix4933 := by decide +kernel

private theorem ok_root_4_11_2_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.l.l suffix4933 = some suffix4933 := by decide +kernel

private theorem ok_root_4_11_2_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.l.r suffix4933 = some suffix4936 := by decide +kernel

private theorem ok_root_4_11_2_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.l.l suffix4936 = some suffix4937 := by decide +kernel

private theorem ok_root_4_11_2_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.l.r suffix4937 = some suffix4958 := by decide +kernel

private theorem ok_root_4_11_2_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.l.l suffix4958 = some suffix4958 := by decide +kernel

private theorem ok_root_4_11_2_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.l.r suffix4958 = some suffix4965 := by decide +kernel

private theorem ok_root_4_11_2_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.l.l suffix4965 = some suffix4966 := by decide +kernel

private theorem ok_root_4_11_2_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.l.r suffix4966 = some suffix4991 := by decide +kernel

private theorem ok_root_4_11_2_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.l.l suffix4991 = some suffix4992 := by decide +kernel

private theorem ok_root_4_11_2_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.l.r suffix4992 = some suffix5011 := by decide +kernel

private theorem ok_root_4_11_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.r T3_4.l T4_11.r T5_2.l suffix4690 = some suffix5011 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.l T4_11.r T5_2.l suffix4691 = some suffix5011
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_4_11_2_b10_b0
            · exact ok_root_4_11_2_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4724)
            · exact ok_root_4_11_2_b10_b2
            · exact ok_root_4_11_2_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
            · exact ok_root_4_11_2_b10_b4
            · exact ok_root_4_11_2_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_4_11_2_b10_b6
            · exact ok_root_4_11_2_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_4_11_2_b10_b8
            · exact ok_root_4_11_2_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_4_11_2_b10_b10
            · exact ok_root_4_11_2_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4834)
            · exact ok_root_4_11_2_b10_b12
            · exact ok_root_4_11_2_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
            · exact ok_root_4_11_2_b10_b14
            · exact ok_root_4_11_2_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
            · exact ok_root_4_11_2_b10_b16
            · exact ok_root_4_11_2_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4909)
            · exact ok_root_4_11_2_b10_b18
            · exact ok_root_4_11_2_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
            · exact ok_root_4_11_2_b10_b20
            · exact ok_root_4_11_2_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
            · exact ok_root_4_11_2_b10_b22
            · exact ok_root_4_11_2_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_4_11_2_b10_b24
            · exact ok_root_4_11_2_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
            · exact ok_root_4_11_2_b10_b26
            · exact ok_root_4_11_2_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
            · exact ok_root_4_11_2_b10_b28
            · exact ok_root_4_11_2_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_4_11_2_b10_b30
            · exact ok_root_4_11_2_b10_b31

private theorem ok_root_4_11_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.l suffix5012 = some suffix5045 := by decide +kernel

private theorem ok_root_4_11_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.r suffix5045 = some suffix5078 := by decide +kernel

private theorem ok_root_4_11_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.l suffix5078 = some suffix5095 := by decide +kernel

private theorem ok_root_4_11_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.r suffix5095 = some suffix5116 := by decide +kernel

private theorem ok_root_4_11_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.l suffix5116 = some suffix5149 := by decide +kernel

private theorem ok_root_4_11_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.r suffix5149 = some suffix5182 := by decide +kernel

private theorem ok_root_4_11_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.l suffix5182 = some suffix5211 := by decide +kernel

private theorem ok_root_4_11_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.r suffix5211 = some suffix5244 := by decide +kernel

private theorem ok_root_4_11_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.l suffix5244 = some suffix5277 := by decide +kernel

private theorem ok_root_4_11_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.r suffix5277 = some suffix5310 := by decide +kernel

private theorem ok_root_4_11_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.l suffix5310 = some suffix5336 := by decide +kernel

private theorem ok_root_4_11_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.r suffix5336 = some suffix5337 := by decide +kernel

private theorem ok_root_4_11_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.l suffix5337 = some suffix5370 := by decide +kernel

private theorem ok_root_4_11_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.r suffix5370 = some suffix5403 := by decide +kernel

private theorem ok_root_4_11_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.l suffix5403 = some suffix5436 := by decide +kernel

private theorem ok_root_4_11_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.r suffix5436 = some suffix5469 := by decide +kernel

private theorem ok_root_4_11_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.l suffix5469 = some suffix5499 := by decide +kernel

private theorem ok_root_4_11_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_2.r.r suffix5499 = some suffix5532 := by decide +kernel

private theorem ok_root_4_11_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.l suffix5532 = some suffix5540 := by decide +kernel

private theorem ok_root_4_11_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_2.r.r suffix5540 = some suffix5559 := by decide +kernel

private theorem ok_root_4_11_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.l suffix5559 = some suffix5592 := by decide +kernel

private theorem ok_root_4_11_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_2.r.r suffix5592 = some suffix5625 := by decide +kernel

private theorem ok_root_4_11_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.l suffix5625 = some suffix5651 := by decide +kernel

private theorem ok_root_4_11_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_2.r.r suffix5651 = some suffix5684 := by decide +kernel

private theorem ok_root_4_11_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.l suffix5684 = some suffix5717 := by decide +kernel

private theorem ok_root_4_11_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_2.r.r suffix5717 = some suffix5750 := by decide +kernel

private theorem ok_root_4_11_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.l suffix5750 = some suffix5777 := by decide +kernel

private theorem ok_root_4_11_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_2.r.r suffix5777 = some suffix5805 := by decide +kernel

private theorem ok_root_4_11_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.l suffix5805 = some suffix5838 := by decide +kernel

private theorem ok_root_4_11_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_2.r.r suffix5838 = some suffix5871 := by decide +kernel

private theorem ok_root_4_11_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.l suffix5871 = some suffix5904 := by decide +kernel

private theorem ok_root_4_11_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_2.r.r suffix5904 = some suffix5937 := by decide +kernel

private theorem ok_root_4_11_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.r T3_4.l T4_11.r T5_2.r suffix5011 = some suffix5937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.l T4_11.r T5_2.r suffix5012 = some suffix5937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
            · exact ok_root_4_11_2_b11_b0
            · exact ok_root_4_11_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
            · exact ok_root_4_11_2_b11_b2
            · exact ok_root_4_11_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_4_11_2_b11_b4
            · exact ok_root_4_11_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_4_11_2_b11_b6
            · exact ok_root_4_11_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
            · exact ok_root_4_11_2_b11_b8
            · exact ok_root_4_11_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_4_11_2_b11_b10
            · exact ok_root_4_11_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
            · exact ok_root_4_11_2_b11_b12
            · exact ok_root_4_11_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_4_11_2_b11_b14
            · exact ok_root_4_11_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5684)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
            · exact ok_root_4_11_2_b11_b16
            · exact ok_root_4_11_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_4_11_2_b11_b18
            · exact ok_root_4_11_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5592)
            · exact ok_root_4_11_2_b11_b20
            · exact ok_root_4_11_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5651)
            · exact ok_root_4_11_2_b11_b22
            · exact ok_root_4_11_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
            · exact ok_root_4_11_2_b11_b24
            · exact ok_root_4_11_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5777)
            · exact ok_root_4_11_2_b11_b26
            · exact ok_root_4_11_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_4_11_2_b11_b28
            · exact ok_root_4_11_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_4_11_2_b11_b30
            · exact ok_root_4_11_2_b11_b31

private theorem ok_root_4_11_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.r T3_4.r T4_11.l T5_2.l suffix5937 = some suffix6067 := by decide +kernel

private theorem ok_root_4_11_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.l suffix6068 = some suffix6099 := by decide +kernel

private theorem ok_root_4_11_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.r suffix6099 = some suffix6132 := by decide +kernel

private theorem ok_root_4_11_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.l suffix6132 = some suffix6165 := by decide +kernel

private theorem ok_root_4_11_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.r suffix6165 = some suffix6198 := by decide +kernel

private theorem ok_root_4_11_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.l suffix6198 = some suffix6199 := by decide +kernel

private theorem ok_root_4_11_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.r suffix6199 = some suffix6200 := by decide +kernel

private theorem ok_root_4_11_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.l suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_4_11_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.r suffix6201 = some suffix6202 := by decide +kernel

private theorem ok_root_4_11_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.l suffix6202 = some suffix6232 := by decide +kernel

private theorem ok_root_4_11_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.r suffix6232 = some suffix6263 := by decide +kernel

private theorem ok_root_4_11_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.l suffix6263 = some suffix6296 := by decide +kernel

private theorem ok_root_4_11_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.r suffix6296 = some suffix6329 := by decide +kernel

private theorem ok_root_4_11_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.l suffix6329 = some suffix6330 := by decide +kernel

private theorem ok_root_4_11_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.r suffix6330 = some suffix6331 := by decide +kernel

private theorem ok_root_4_11_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.l suffix6331 = some suffix6332 := by decide +kernel

private theorem ok_root_4_11_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.r suffix6332 = some suffix6333 := by decide +kernel

private theorem ok_root_4_11_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.l suffix6333 = some suffix6334 := by decide +kernel

private theorem ok_root_4_11_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.l.l T5_2.r.r suffix6334 = some suffix6335 := by decide +kernel

private theorem ok_root_4_11_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.l suffix6335 = some suffix6363 := by decide +kernel

private theorem ok_root_4_11_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.l.r T5_2.r.r suffix6363 = some suffix6396 := by decide +kernel

private theorem ok_root_4_11_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.l suffix6396 = some suffix6396 := by decide +kernel

private theorem ok_root_4_11_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.l.l T5_2.r.r suffix6396 = some suffix6397 := by decide +kernel

private theorem ok_root_4_11_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.l suffix6397 = some suffix6398 := by decide +kernel

private theorem ok_root_4_11_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.l.r T5_2.r.r suffix6398 = some suffix6399 := by decide +kernel

private theorem ok_root_4_11_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.l suffix6399 = some suffix6400 := by decide +kernel

private theorem ok_root_4_11_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.l.l T5_2.r.r suffix6400 = some suffix6401 := by decide +kernel

private theorem ok_root_4_11_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.l suffix6401 = some suffix6432 := by decide +kernel

private theorem ok_root_4_11_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.l.r T5_2.r.r suffix6432 = some suffix6465 := by decide +kernel

private theorem ok_root_4_11_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.l suffix6465 = some suffix6465 := by decide +kernel

private theorem ok_root_4_11_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.l.l T5_2.r.r suffix6465 = some suffix6466 := by decide +kernel

private theorem ok_root_4_11_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.l suffix6466 = some suffix6467 := by decide +kernel

private theorem ok_root_4_11_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.l.r T5_2.r.r suffix6467 = some suffix6468 := by decide +kernel

private theorem ok_root_4_11_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.r T3_4.r T4_11.l T5_2.r suffix6067 = some suffix6468 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.r T4_11.l T5_2.r suffix6068 = some suffix6468
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6099)
            · exact ok_root_4_11_2_b13_b0
            · exact ok_root_4_11_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6165)
            · exact ok_root_4_11_2_b13_b2
            · exact ok_root_4_11_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
            · exact ok_root_4_11_2_b13_b4
            · exact ok_root_4_11_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
            · exact ok_root_4_11_2_b13_b6
            · exact ok_root_4_11_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
            · exact ok_root_4_11_2_b13_b8
            · exact ok_root_4_11_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6296)
            · exact ok_root_4_11_2_b13_b10
            · exact ok_root_4_11_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
            · exact ok_root_4_11_2_b13_b12
            · exact ok_root_4_11_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
            · exact ok_root_4_11_2_b13_b14
            · exact ok_root_4_11_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
            · exact ok_root_4_11_2_b13_b16
            · exact ok_root_4_11_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
            · exact ok_root_4_11_2_b13_b18
            · exact ok_root_4_11_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
            · exact ok_root_4_11_2_b13_b20
            · exact ok_root_4_11_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6398)
            · exact ok_root_4_11_2_b13_b22
            · exact ok_root_4_11_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
            · exact ok_root_4_11_2_b13_b24
            · exact ok_root_4_11_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_4_11_2_b13_b26
            · exact ok_root_4_11_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6465)
            · exact ok_root_4_11_2_b13_b28
            · exact ok_root_4_11_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6467)
            · exact ok_root_4_11_2_b13_b30
            · exact ok_root_4_11_2_b13_b31

private theorem ok_root_4_11_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.r T3_4.r T4_11.r T5_2.l suffix6468 = some suffix6597 := by decide +kernel

private theorem ok_root_4_11_2_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.l T5_2.r.l suffix6598 = some suffix6631 := by decide +kernel

private theorem ok_root_4_11_2_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.l T5_2.r.r suffix6631 = some suffix6664 := by decide +kernel

private theorem ok_root_4_11_2_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.r T5_2.r.l suffix6664 = some suffix6690 := by decide +kernel

private theorem ok_root_4_11_2_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.r T5_2.r.r suffix6690 = some suffix6723 := by decide +kernel

private theorem ok_root_4_11_2_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.l T5_2.r.l suffix6723 = some suffix6724 := by decide +kernel

private theorem ok_root_4_11_2_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.l T5_2.r.r suffix6724 = some suffix6725 := by decide +kernel

private theorem ok_root_4_11_2_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.r T5_2.r.l suffix6725 = some suffix6726 := by decide +kernel

private theorem ok_root_4_11_2_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.r T5_2.r.r suffix6726 = some suffix6727 := by decide +kernel

private theorem ok_root_4_11_2_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.l T5_2.r.l suffix6727 = some suffix6760 := by decide +kernel

private theorem ok_root_4_11_2_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.l T5_2.r.r suffix6760 = some suffix6793 := by decide +kernel

private theorem ok_root_4_11_2_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.r T5_2.r.l suffix6793 = some suffix6826 := by decide +kernel

private theorem ok_root_4_11_2_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.r T5_2.r.r suffix6826 = some suffix6859 := by decide +kernel

private theorem ok_root_4_11_2_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.l T5_2.r.l suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_4_11_2_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.l T5_2.r.r suffix6860 = some suffix6861 := by decide +kernel

private theorem ok_root_4_11_2_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.r T5_2.r.l suffix6861 = some suffix6862 := by decide +kernel

private theorem ok_root_4_11_2_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.r T5_2.r.r suffix6862 = some suffix6863 := by decide +kernel

private theorem ok_root_4_11_2_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.l T5_2.r.l suffix6863 = some suffix6893 := by decide +kernel

private theorem ok_root_4_11_2_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.l T5_2.r.r suffix6893 = some suffix6926 := by decide +kernel

private theorem ok_root_4_11_2_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.r T5_2.r.l suffix6926 = some suffix6943 := by decide +kernel

private theorem ok_root_4_11_2_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.r T5_2.r.r suffix6943 = some suffix6975 := by decide +kernel

private theorem ok_root_4_11_2_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.l T5_2.r.l suffix6975 = some suffix6976 := by decide +kernel

private theorem ok_root_4_11_2_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.l T5_2.r.r suffix6976 = some suffix6977 := by decide +kernel

private theorem ok_root_4_11_2_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.r T5_2.r.l suffix6977 = some suffix6978 := by decide +kernel

private theorem ok_root_4_11_2_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.r T5_2.r.r suffix6978 = some suffix6979 := by decide +kernel

private theorem ok_root_4_11_2_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.l T5_2.r.l suffix6979 = some suffix7012 := by decide +kernel

private theorem ok_root_4_11_2_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.l T5_2.r.r suffix7012 = some suffix7045 := by decide +kernel

private theorem ok_root_4_11_2_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.r T5_2.r.l suffix7045 = some suffix7075 := by decide +kernel

private theorem ok_root_4_11_2_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.r T5_2.r.r suffix7075 = some suffix7108 := by decide +kernel

private theorem ok_root_4_11_2_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.l T5_2.r.l suffix7108 = some suffix7109 := by decide +kernel

private theorem ok_root_4_11_2_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.l T5_2.r.r suffix7109 = some suffix7110 := by decide +kernel

private theorem ok_root_4_11_2_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.r T5_2.r.l suffix7110 = some suffix7111 := by decide +kernel

private theorem ok_root_4_11_2_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.r T5_2.r.r suffix7111 = some suffix7112 := by decide +kernel

private theorem ok_root_4_11_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.r T3_4.r T4_11.r T5_2.r suffix6597 = some suffix7112 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.r T4_11.r T5_2.r suffix6598 = some suffix7112
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
            · exact ok_root_4_11_2_b15_b0
            · exact ok_root_4_11_2_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_4_11_2_b15_b2
            · exact ok_root_4_11_2_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
            · exact ok_root_4_11_2_b15_b4
            · exact ok_root_4_11_2_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
            · exact ok_root_4_11_2_b15_b6
            · exact ok_root_4_11_2_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_4_11_2_b15_b8
            · exact ok_root_4_11_2_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
            · exact ok_root_4_11_2_b15_b10
            · exact ok_root_4_11_2_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_4_11_2_b15_b12
            · exact ok_root_4_11_2_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6862)
            · exact ok_root_4_11_2_b15_b14
            · exact ok_root_4_11_2_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_4_11_2_b15_b16
            · exact ok_root_4_11_2_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_4_11_2_b15_b18
            · exact ok_root_4_11_2_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
            · exact ok_root_4_11_2_b15_b20
            · exact ok_root_4_11_2_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_4_11_2_b15_b22
            · exact ok_root_4_11_2_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_4_11_2_b15_b24
            · exact ok_root_4_11_2_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_4_11_2_b15_b26
            · exact ok_root_4_11_2_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7109)
            · exact ok_root_4_11_2_b15_b28
            · exact ok_root_4_11_2_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
            · exact ok_root_4_11_2_b15_b30
            · exact ok_root_4_11_2_b15_b31

private theorem ok_root_4_11_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_5.l T3_4.l T4_11.l T5_2.l suffix7112 = some suffix7113 := by decide +kernel

private theorem ok_root_4_11_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_5.l T3_4.l T4_11.l T5_2.r suffix7113 = some suffix7118 := by decide +kernel

private theorem ok_root_4_11_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_5.l T3_4.l T4_11.r T5_2.l suffix7118 = some suffix7119 := by decide +kernel

private theorem ok_root_4_11_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_5.l T3_4.l T4_11.r T5_2.r suffix7119 = some suffix7125 := by decide +kernel

private theorem ok_root_4_11_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_5.l T3_4.r T4_11.l T5_2.l suffix7125 = some suffix7125 := by decide +kernel

private theorem ok_root_4_11_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_5.l T3_4.r T4_11.l T5_2.r suffix7125 = some suffix7126 := by decide +kernel

private theorem ok_root_4_11_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_5.l T3_4.r T4_11.r T5_2.l suffix7126 = some suffix7126 := by decide +kernel

private theorem ok_root_4_11_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_5.l T3_4.r T4_11.r T5_2.r suffix7126 = some suffix7129 := by decide +kernel

private theorem ok_root_4_11_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_5.r T3_4.l T4_11.l T5_2.l suffix7129 = some suffix7130 := by decide +kernel

private theorem ok_root_4_11_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_5.r T3_4.l T4_11.l T5_2.r suffix7130 = some suffix7139 := by decide +kernel

private theorem ok_root_4_11_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_5.r T3_4.l T4_11.r T5_2.l suffix7139 = some suffix7146 := by decide +kernel

private theorem ok_root_4_11_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_5.r T3_4.l T4_11.r T5_2.r suffix7146 = some suffix7379 := by decide +kernel

private theorem ok_root_4_11_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.r T2_5.r T3_4.r T4_11.l T5_2.l suffix7379 = some suffix7380 := by decide +kernel

private theorem ok_root_4_11_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.r T2_5.r T3_4.r T4_11.l T5_2.r suffix7380 = some suffix7387 := by decide +kernel

private theorem ok_root_4_11_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.r T2_5.r T3_4.r T4_11.r T5_2.l suffix7387 = some suffix7390 := by decide +kernel

private theorem ok_root_4_11_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.r T2_5.r T3_4.r T4_11.r T5_2.r suffix7390 = some suffix7522 := by decide +kernel

private theorem ok_root_4_11_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_11.v).add T5_2.v) T1_1 T2_5 T3_4 T4_11 T5_2 suffix2803 = some suffix7522 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_5 T3_4 T4_11 T5_2 suffix2804 = some suffix7522
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
            · exact ok_root_4_11_2_b0
            · exact ok_root_4_11_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_4_11_2_b2
            · exact ok_root_4_11_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
            · exact ok_root_4_11_2_b4
            · exact ok_root_4_11_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_4_11_2_b6
            · exact ok_root_4_11_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4090)
            · exact ok_root_4_11_2_b8
            · exact ok_root_4_11_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
            · exact ok_root_4_11_2_b10
            · exact ok_root_4_11_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6067)
            · exact ok_root_4_11_2_b12
            · exact ok_root_4_11_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
            · exact ok_root_4_11_2_b14
            · exact ok_root_4_11_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
            · exact ok_root_4_11_2_b16
            · exact ok_root_4_11_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7119)
            · exact ok_root_4_11_2_b18
            · exact ok_root_4_11_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
            · exact ok_root_4_11_2_b20
            · exact ok_root_4_11_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7126)
            · exact ok_root_4_11_2_b22
            · exact ok_root_4_11_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7379)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7130)
            · exact ok_root_4_11_2_b24
            · exact ok_root_4_11_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7146)
            · exact ok_root_4_11_2_b26
            · exact ok_root_4_11_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7380)
            · exact ok_root_4_11_2_b28
            · exact ok_root_4_11_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
            · exact ok_root_4_11_2_b30
            · exact ok_root_4_11_2_b31

private theorem ok_root_4_11_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_3.l suffix7523 = some suffix7597 := by decide +kernel

private theorem ok_root_4_11_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_3.r suffix7597 = some suffix7598 := by decide +kernel

private theorem ok_root_4_11_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_3.l suffix7598 = some suffix7721 := by decide +kernel

private theorem ok_root_4_11_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_3.r suffix7721 = some suffix7722 := by decide +kernel

private theorem ok_root_4_11_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_3.l suffix7722 = some suffix7771 := by decide +kernel

private theorem ok_root_4_11_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_3.r suffix7771 = some suffix7772 := by decide +kernel

private theorem ok_root_4_11_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_3.l suffix7772 = some suffix7903 := by decide +kernel

private theorem ok_root_4_11_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_3.r suffix7903 = some suffix7910 := by decide +kernel

private theorem ok_root_4_11_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_5.r T3_4.l T4_11.l T5_3.l suffix7910 = some suffix8150 := by decide +kernel

private theorem ok_root_4_11_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_5.r T3_4.l T4_11.l T5_3.r suffix8150 = some suffix8151 := by decide +kernel

private theorem ok_root_4_11_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_3.l.l suffix8152 = some suffix8177 := by decide +kernel

private theorem ok_root_4_11_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.l T5_3.l.r suffix8177 = some suffix8178 := by decide +kernel

private theorem ok_root_4_11_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_3.l.l suffix8178 = some suffix8179 := by decide +kernel

private theorem ok_root_4_11_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.r.r T5_3.l.r suffix8179 = some suffix8180 := by decide +kernel

private theorem ok_root_4_11_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_3.l.l suffix8180 = some suffix8213 := by decide +kernel

private theorem ok_root_4_11_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.l T5_3.l.r suffix8213 = some suffix8237 := by decide +kernel

private theorem ok_root_4_11_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_3.l.l suffix8237 = some suffix8268 := by decide +kernel

private theorem ok_root_4_11_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.r.r T5_3.l.r suffix8268 = some suffix8279 := by decide +kernel

private theorem ok_root_4_11_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_3.l.l suffix8279 = some suffix8301 := by decide +kernel

private theorem ok_root_4_11_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.l T5_3.l.r suffix8301 = some suffix8302 := by decide +kernel

private theorem ok_root_4_11_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_3.l.l suffix8302 = some suffix8303 := by decide +kernel

private theorem ok_root_4_11_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.r.r T5_3.l.r suffix8303 = some suffix8303 := by decide +kernel

private theorem ok_root_4_11_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_3.l.l suffix8303 = some suffix8336 := by decide +kernel

private theorem ok_root_4_11_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.l T5_3.l.r suffix8336 = some suffix8354 := by decide +kernel

private theorem ok_root_4_11_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_3.l.l suffix8354 = some suffix8379 := by decide +kernel

private theorem ok_root_4_11_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.r.r T5_3.l.r suffix8379 = some suffix8386 := by decide +kernel

private theorem ok_root_4_11_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_3.l.l suffix8386 = some suffix8409 := by decide +kernel

private theorem ok_root_4_11_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.l T5_3.l.r suffix8409 = some suffix8410 := by decide +kernel

private theorem ok_root_4_11_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_3.l.l suffix8410 = some suffix8421 := by decide +kernel

private theorem ok_root_4_11_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.r.r T5_3.l.r suffix8421 = some suffix8422 := by decide +kernel

private theorem ok_root_4_11_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_3.l.l suffix8422 = some suffix8455 := by decide +kernel

private theorem ok_root_4_11_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.l T5_3.l.r suffix8455 = some suffix8479 := by decide +kernel

private theorem ok_root_4_11_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_3.l.l suffix8479 = some suffix8512 := by decide +kernel

private theorem ok_root_4_11_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.r.r T5_3.l.r suffix8512 = some suffix8533 := by decide +kernel

private theorem ok_root_4_11_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_3.l.l suffix8533 = some suffix8557 := by decide +kernel

private theorem ok_root_4_11_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.l T5_3.l.r suffix8557 = some suffix8558 := by decide +kernel

private theorem ok_root_4_11_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_3.l.l suffix8558 = some suffix8577 := by decide +kernel

private theorem ok_root_4_11_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.r.r T5_3.l.r suffix8577 = some suffix8578 := by decide +kernel

private theorem ok_root_4_11_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_3.l.l suffix8578 = some suffix8611 := by decide +kernel

private theorem ok_root_4_11_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.l T5_3.l.r suffix8611 = some suffix8634 := by decide +kernel

private theorem ok_root_4_11_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_3.l.l suffix8634 = some suffix8667 := by decide +kernel

private theorem ok_root_4_11_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.r T4_11.r.r T5_3.l.r suffix8667 = some suffix8689 := by decide +kernel

private theorem ok_root_4_11_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_5.r T3_4.l T4_11.r T5_3.l suffix8151 = some suffix8689 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.l T4_11.r T5_3.l suffix8152 = some suffix8689
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8386)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8279)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
            · exact ok_root_4_11_3_b10_b0
            · exact ok_root_4_11_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_4_11_3_b10_b2
            · exact ok_root_4_11_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8213)
            · exact ok_root_4_11_3_b10_b4
            · exact ok_root_4_11_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8268)
            · exact ok_root_4_11_3_b10_b6
            · exact ok_root_4_11_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
            · exact ok_root_4_11_3_b10_b8
            · exact ok_root_4_11_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_4_11_3_b10_b10
            · exact ok_root_4_11_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8336)
            · exact ok_root_4_11_3_b10_b12
            · exact ok_root_4_11_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
            · exact ok_root_4_11_3_b10_b14
            · exact ok_root_4_11_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8533)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8409)
            · exact ok_root_4_11_3_b10_b16
            · exact ok_root_4_11_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8421)
            · exact ok_root_4_11_3_b10_b18
            · exact ok_root_4_11_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
            · exact ok_root_4_11_3_b10_b20
            · exact ok_root_4_11_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
            · exact ok_root_4_11_3_b10_b22
            · exact ok_root_4_11_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8557)
            · exact ok_root_4_11_3_b10_b24
            · exact ok_root_4_11_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8577)
            · exact ok_root_4_11_3_b10_b26
            · exact ok_root_4_11_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8611)
            · exact ok_root_4_11_3_b10_b28
            · exact ok_root_4_11_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
            · exact ok_root_4_11_3_b10_b30
            · exact ok_root_4_11_3_b10_b31

private theorem ok_root_4_11_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_5.r T3_4.l T4_11.r T5_3.r suffix8689 = some suffix8696 := by decide +kernel

private theorem ok_root_4_11_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.l T2_5.r T3_4.r T4_11.l T5_3.l suffix8696 = some suffix8913 := by decide +kernel

private theorem ok_root_4_11_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.l T2_5.r T3_4.r T4_11.l T5_3.r suffix8913 = some suffix8914 := by decide +kernel

private theorem ok_root_4_11_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.l T5_3.l.l suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_4_11_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.l T5_3.l.r suffix8948 = some suffix8981 := by decide +kernel

private theorem ok_root_4_11_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.r T5_3.l.l suffix8981 = some suffix9014 := by decide +kernel

private theorem ok_root_4_11_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.r.l T4_11.r.r T5_3.l.r suffix9014 = some suffix9038 := by decide +kernel

private theorem ok_root_4_11_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.l T5_3.l.l suffix9038 = some suffix9039 := by decide +kernel

private theorem ok_root_4_11_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.l T5_3.l.r suffix9039 = some suffix9040 := by decide +kernel

private theorem ok_root_4_11_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.r T5_3.l.l suffix9040 = some suffix9041 := by decide +kernel

private theorem ok_root_4_11_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.l T3_4.r.r T4_11.r.r T5_3.l.r suffix9041 = some suffix9042 := by decide +kernel

private theorem ok_root_4_11_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.l T5_3.l.l suffix9042 = some suffix9075 := by decide +kernel

private theorem ok_root_4_11_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.l T5_3.l.r suffix9075 = some suffix9107 := by decide +kernel

private theorem ok_root_4_11_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.r T5_3.l.l suffix9107 = some suffix9140 := by decide +kernel

private theorem ok_root_4_11_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.r.l T4_11.r.r T5_3.l.r suffix9140 = some suffix9166 := by decide +kernel

private theorem ok_root_4_11_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.l T5_3.l.l suffix9166 = some suffix9167 := by decide +kernel

private theorem ok_root_4_11_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.l T5_3.l.r suffix9167 = some suffix9168 := by decide +kernel

private theorem ok_root_4_11_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.r T5_3.l.l suffix9168 = some suffix9169 := by decide +kernel

private theorem ok_root_4_11_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.l T2_5.r.r T3_4.r.r T4_11.r.r T5_3.l.r suffix9169 = some suffix9170 := by decide +kernel

private theorem ok_root_4_11_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.l T5_3.l.l suffix9170 = some suffix9203 := by decide +kernel

private theorem ok_root_4_11_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.l T5_3.l.r suffix9203 = some suffix9235 := by decide +kernel

private theorem ok_root_4_11_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.r T5_3.l.l suffix9235 = some suffix9268 := by decide +kernel

private theorem ok_root_4_11_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.r.l T4_11.r.r T5_3.l.r suffix9268 = some suffix9301 := by decide +kernel

private theorem ok_root_4_11_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.l T5_3.l.l suffix9301 = some suffix9302 := by decide +kernel

private theorem ok_root_4_11_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.l T5_3.l.r suffix9302 = some suffix9303 := by decide +kernel

private theorem ok_root_4_11_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.r T5_3.l.l suffix9303 = some suffix9304 := by decide +kernel

private theorem ok_root_4_11_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.l T3_4.r.r T4_11.r.r T5_3.l.r suffix9304 = some suffix9305 := by decide +kernel

private theorem ok_root_4_11_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.l T5_3.l.l suffix9305 = some suffix9338 := by decide +kernel

private theorem ok_root_4_11_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.l T5_3.l.r suffix9338 = some suffix9371 := by decide +kernel

private theorem ok_root_4_11_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.r T5_3.l.l suffix9371 = some suffix9404 := by decide +kernel

private theorem ok_root_4_11_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.l.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.r.l T4_11.r.r T5_3.l.r suffix9404 = some suffix9437 := by decide +kernel

private theorem ok_root_4_11_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.l T5_3.l.l suffix9437 = some suffix9438 := by decide +kernel

private theorem ok_root_4_11_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.l.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.l T5_3.l.r suffix9438 = some suffix9439 := by decide +kernel

private theorem ok_root_4_11_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.l.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.r T5_3.l.l suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_4_11_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.r.r.v).add T4_11.r.r.v).add T5_3.l.r.v) T1_1.l.r T2_5.r.r T3_4.r.r T4_11.r.r T5_3.l.r suffix9440 = some suffix9441 := by decide +kernel

private theorem ok_root_4_11_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.l T2_5.r T3_4.r T4_11.r T5_3.l suffix8914 = some suffix9441 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_4.r T4_11.r T5_3.l suffix8915 = some suffix9441
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9042)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_4_11_3_b14_b0
            · exact ok_root_4_11_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9014)
            · exact ok_root_4_11_3_b14_b2
            · exact ok_root_4_11_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9039)
            · exact ok_root_4_11_3_b14_b4
            · exact ok_root_4_11_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9041)
            · exact ok_root_4_11_3_b14_b6
            · exact ok_root_4_11_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9075)
            · exact ok_root_4_11_3_b14_b8
            · exact ok_root_4_11_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9140)
            · exact ok_root_4_11_3_b14_b10
            · exact ok_root_4_11_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9167)
            · exact ok_root_4_11_3_b14_b12
            · exact ok_root_4_11_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
            · exact ok_root_4_11_3_b14_b14
            · exact ok_root_4_11_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9203)
            · exact ok_root_4_11_3_b14_b16
            · exact ok_root_4_11_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9268)
            · exact ok_root_4_11_3_b14_b18
            · exact ok_root_4_11_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
            · exact ok_root_4_11_3_b14_b20
            · exact ok_root_4_11_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9304)
            · exact ok_root_4_11_3_b14_b22
            · exact ok_root_4_11_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9338)
            · exact ok_root_4_11_3_b14_b24
            · exact ok_root_4_11_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
            · exact ok_root_4_11_3_b14_b26
            · exact ok_root_4_11_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
            · exact ok_root_4_11_3_b14_b28
            · exact ok_root_4_11_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_4_11_3_b14_b30
            · exact ok_root_4_11_3_b14_b31

private theorem ok_root_4_11_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.l T2_5.r T3_4.r T4_11.r T5_3.r suffix9441 = some suffix9458 := by decide +kernel

private theorem ok_root_4_11_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_5.l T3_4.l T4_11.l T5_3.l suffix9458 = some suffix9459 := by decide +kernel

private theorem ok_root_4_11_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_5.l T3_4.l T4_11.l T5_3.r suffix9459 = some suffix9459 := by decide +kernel

private theorem ok_root_4_11_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_5.l T3_4.l T4_11.r T5_3.l suffix9459 = some suffix9465 := by decide +kernel

private theorem ok_root_4_11_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_5.l T3_4.l T4_11.r T5_3.r suffix9465 = some suffix9466 := by decide +kernel

private theorem ok_root_4_11_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_5.l T3_4.r T4_11.l T5_3.l suffix9466 = some suffix9467 := by decide +kernel

private theorem ok_root_4_11_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_5.l T3_4.r T4_11.l T5_3.r suffix9467 = some suffix9467 := by decide +kernel

private theorem ok_root_4_11_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_5.l T3_4.r T4_11.r T5_3.l suffix9467 = some suffix9476 := by decide +kernel

private theorem ok_root_4_11_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_5.l T3_4.r T4_11.r T5_3.r suffix9476 = some suffix9477 := by decide +kernel

private theorem ok_root_4_11_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_5.r T3_4.l T4_11.l T5_3.l suffix9477 = some suffix9484 := by decide +kernel

private theorem ok_root_4_11_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_5.r T3_4.l T4_11.l T5_3.r suffix9484 = some suffix9484 := by decide +kernel

private theorem ok_root_4_11_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_5.r T3_4.l T4_11.r T5_3.l suffix9484 = some suffix9619 := by decide +kernel

private theorem ok_root_4_11_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_5.r T3_4.l T4_11.r T5_3.r suffix9619 = some suffix9620 := by decide +kernel

private theorem ok_root_4_11_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.l.v) T1_1.r T2_5.r T3_4.r T4_11.l T5_3.l suffix9620 = some suffix9621 := by decide +kernel

private theorem ok_root_4_11_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.l.v).add T5_3.r.v) T1_1.r T2_5.r T3_4.r T4_11.l T5_3.r suffix9621 = some suffix9622 := by decide +kernel

private theorem ok_root_4_11_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.l.v) T1_1.r T2_5.r T3_4.r T4_11.r T5_3.l suffix9622 = some suffix9743 := by decide +kernel

private theorem ok_root_4_11_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_11.r.v).add T5_3.r.v) T1_1.r T2_5.r T3_4.r T4_11.r T5_3.r suffix9743 = some suffix9754 := by decide +kernel

private theorem ok_root_4_11_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_11.v).add T5_3.v) T1_1 T2_5 T3_4 T4_11 T5_3 suffix7522 = some suffix9754 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_5 T3_4 T4_11 T5_3 suffix7523 = some suffix9754
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9458)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7597)
            · exact ok_root_4_11_3_b0
            · exact ok_root_4_11_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_4_11_3_b2
            · exact ok_root_4_11_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_4_11_3_b4
            · exact ok_root_4_11_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7903)
            · exact ok_root_4_11_3_b6
            · exact ok_root_4_11_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8150)
            · exact ok_root_4_11_3_b8
            · exact ok_root_4_11_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
            · exact ok_root_4_11_3_b10
            · exact ok_root_4_11_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
            · exact ok_root_4_11_3_b12
            · exact ok_root_4_11_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9441)
            · exact ok_root_4_11_3_b14
            · exact ok_root_4_11_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9477)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
            · exact ok_root_4_11_3_b16
            · exact ok_root_4_11_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9465)
            · exact ok_root_4_11_3_b18
            · exact ok_root_4_11_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
            · exact ok_root_4_11_3_b20
            · exact ok_root_4_11_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
            · exact ok_root_4_11_3_b22
            · exact ok_root_4_11_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9620)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9484)
            · exact ok_root_4_11_3_b24
            · exact ok_root_4_11_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9619)
            · exact ok_root_4_11_3_b26
            · exact ok_root_4_11_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9621)
            · exact ok_root_4_11_3_b28
            · exact ok_root_4_11_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
            · exact ok_root_4_11_3_b30
            · exact ok_root_4_11_3_b31

private theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix9754 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_8 : run_root_4_11 T5_8 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix9757 = some suffix9757 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix2794 = some suffix9757 := by
  have h12 : allH [] run_root_4_11 suffix9757 = some suffix9757 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix2438 = some suffix9757 := by
  have h12 : allH [] run_root_4 suffix9757 = some suffix9757 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix9757 = some suffix9803 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9803 = some suffix9805 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9805 = some suffix9806 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9806 = some suffix9816 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9816 = some suffix9935 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix9935 = some suffix10010 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix10010 = some suffix10028 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_5.v) T1_1 T2_5 L3 L4 L5 suffix0 = some suffix10028 := by
  have h12 : allH [] run_root suffix10028 = some suffix10028 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_5 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_05

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_5 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_5 L3 L4 L5 hs_1_5 = true := by
  rw [Replay01_05.original]
  exact Replay01_05.checked
#print axioms sub2_1_5
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_5 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
