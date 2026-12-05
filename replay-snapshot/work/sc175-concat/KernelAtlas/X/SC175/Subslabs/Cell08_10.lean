import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_10.v).add v.v) T1_8 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix52 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add v.v) T1_8 T2_10 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix52 = some suffix115 := by decide +kernel

private noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_1.v).add v.v) T1_8 T2_10 T3_2 T4_1 v

private theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix115 = some suffix115 := by decide +kernel

private theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix115 = some suffix130 := by decide +kernel

private theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.l suffix131 = some suffix140 := by decide +kernel

private theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.l T5_8.r suffix140 = some suffix141 := by decide +kernel

private theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.l suffix141 = some suffix142 := by decide +kernel

private theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.l T4_1.r T5_8.r suffix142 = some suffix143 := by decide +kernel

private theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.l suffix143 = some suffix148 := by decide +kernel

private theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.l T5_8.r suffix148 = some suffix149 := by decide +kernel

private theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.l suffix149 = some suffix150 := by decide +kernel

private theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_2.r T4_1.r T5_8.r suffix150 = some suffix151 := by decide +kernel

private theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.l suffix151 = some suffix152 := by decide +kernel

private theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.l T5_8.r suffix152 = some suffix153 := by decide +kernel

private theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.l suffix153 = some suffix153 := by decide +kernel

private theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.l T4_1.r T5_8.r suffix153 = some suffix153 := by decide +kernel

private theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.l suffix153 = some suffix153 := by decide +kernel

private theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.l T5_8.r suffix153 = some suffix154 := by decide +kernel

private theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.l suffix154 = some suffix154 := by decide +kernel

private theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_2.r T4_1.r T5_8.r suffix154 = some suffix154 := by decide +kernel

private theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.l suffix154 = some suffix355 := by decide +kernel

private theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.l T5_8.r suffix355 = some suffix520 := by decide +kernel

private theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.l suffix520 = some suffix569 := by decide +kernel

private theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.l T4_1.r T5_8.r suffix569 = some suffix648 := by decide +kernel

private theorem ok_root_2_1_8_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix649 = some suffix650 := by decide +kernel

private theorem ok_root_2_1_8_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix650 = some suffix682 := by decide +kernel

private theorem ok_root_2_1_8_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix682 = some suffix683 := by decide +kernel

private theorem ok_root_2_1_8_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix683 = some suffix715 := by decide +kernel

private theorem ok_root_2_1_8_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix715 = some suffix716 := by decide +kernel

private theorem ok_root_2_1_8_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix716 = some suffix727 := by decide +kernel

private theorem ok_root_2_1_8_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix727 = some suffix728 := by decide +kernel

private theorem ok_root_2_1_8_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix728 = some suffix746 := by decide +kernel

private theorem ok_root_2_1_8_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix746 = some suffix747 := by decide +kernel

private theorem ok_root_2_1_8_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix747 = some suffix748 := by decide +kernel

private theorem ok_root_2_1_8_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix748 = some suffix749 := by decide +kernel

private theorem ok_root_2_1_8_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix749 = some suffix750 := by decide +kernel

private theorem ok_root_2_1_8_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix750 = some suffix750 := by decide +kernel

private theorem ok_root_2_1_8_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix750 = some suffix751 := by decide +kernel

private theorem ok_root_2_1_8_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix751 = some suffix751 := by decide +kernel

private theorem ok_root_2_1_8_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix751 = some suffix752 := by decide +kernel

private theorem ok_root_2_1_8_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix752 = some suffix774 := by decide +kernel

private theorem ok_root_2_1_8_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix774 = some suffix807 := by decide +kernel

private theorem ok_root_2_1_8_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix807 = some suffix840 := by decide +kernel

private theorem ok_root_2_1_8_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix840 = some suffix873 := by decide +kernel

private theorem ok_root_2_1_8_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix873 = some suffix879 := by decide +kernel

private theorem ok_root_2_1_8_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix879 = some suffix908 := by decide +kernel

private theorem ok_root_2_1_8_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix908 = some suffix930 := by decide +kernel

private theorem ok_root_2_1_8_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix930 = some suffix963 := by decide +kernel

private theorem ok_root_2_1_8_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix963 = some suffix964 := by decide +kernel

private theorem ok_root_2_1_8_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix964 = some suffix993 := by decide +kernel

private theorem ok_root_2_1_8_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix993 = some suffix994 := by decide +kernel

private theorem ok_root_2_1_8_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix994 = some suffix1027 := by decide +kernel

private theorem ok_root_2_1_8_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix1027 = some suffix1028 := by decide +kernel

private theorem ok_root_2_1_8_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix1028 = some suffix1044 := by decide +kernel

private theorem ok_root_2_1_8_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix1044 = some suffix1045 := by decide +kernel

private theorem ok_root_2_1_8_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix1045 = some suffix1072 := by decide +kernel

private theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.l suffix648 = some suffix1072 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.l suffix649 = some suffix1072
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_2_1_8_b20_b0
            · exact ok_root_2_1_8_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_2_1_8_b20_b2
            · exact ok_root_2_1_8_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_2_1_8_b20_b4
            · exact ok_root_2_1_8_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_1_8_b20_b6
            · exact ok_root_2_1_8_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
            · exact ok_root_2_1_8_b20_b8
            · exact ok_root_2_1_8_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
            · exact ok_root_2_1_8_b20_b10
            · exact ok_root_2_1_8_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
            · exact ok_root_2_1_8_b20_b12
            · exact ok_root_2_1_8_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
            · exact ok_root_2_1_8_b20_b14
            · exact ok_root_2_1_8_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
            · exact ok_root_2_1_8_b20_b16
            · exact ok_root_2_1_8_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_1_8_b20_b18
            · exact ok_root_2_1_8_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_2_1_8_b20_b20
            · exact ok_root_2_1_8_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_2_1_8_b20_b22
            · exact ok_root_2_1_8_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_2_1_8_b20_b24
            · exact ok_root_2_1_8_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
            · exact ok_root_2_1_8_b20_b26
            · exact ok_root_2_1_8_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1028)
            · exact ok_root_2_1_8_b20_b28
            · exact ok_root_2_1_8_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1045)
            · exact ok_root_2_1_8_b20_b30
            · exact ok_root_2_1_8_b20_b31

private theorem ok_root_2_1_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix1073 = some suffix1101 := by decide +kernel

private theorem ok_root_2_1_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_2_1_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix1102 = some suffix1135 := by decide +kernel

private theorem ok_root_2_1_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1135 = some suffix1136 := by decide +kernel

private theorem ok_root_2_1_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1136 = some suffix1148 := by decide +kernel

private theorem ok_root_2_1_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1148 = some suffix1149 := by decide +kernel

private theorem ok_root_2_1_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1149 = some suffix1150 := by decide +kernel

private theorem ok_root_2_1_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1150 = some suffix1151 := by decide +kernel

private theorem ok_root_2_1_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1151 = some suffix1152 := by decide +kernel

private theorem ok_root_2_1_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1152 = some suffix1153 := by decide +kernel

private theorem ok_root_2_1_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_2_1_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_2_1_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l suffix1155 = some suffix1156 := by decide +kernel

private theorem ok_root_2_1_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r suffix1156 = some suffix1157 := by decide +kernel

private theorem ok_root_2_1_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l suffix1157 = some suffix1158 := by decide +kernel

private theorem ok_root_2_1_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r suffix1158 = some suffix1159 := by decide +kernel

private theorem ok_root_2_1_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix1159 = some suffix1192 := by decide +kernel

private theorem ok_root_2_1_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix1192 = some suffix1193 := by decide +kernel

private theorem ok_root_2_1_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix1193 = some suffix1226 := by decide +kernel

private theorem ok_root_2_1_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1226 = some suffix1259 := by decide +kernel

private theorem ok_root_2_1_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1259 = some suffix1288 := by decide +kernel

private theorem ok_root_2_1_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1288 = some suffix1289 := by decide +kernel

private theorem ok_root_2_1_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1289 = some suffix1322 := by decide +kernel

private theorem ok_root_2_1_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1322 = some suffix1351 := by decide +kernel

private theorem ok_root_2_1_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1351 = some suffix1384 := by decide +kernel

private theorem ok_root_2_1_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1384 = some suffix1385 := by decide +kernel

private theorem ok_root_2_1_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l suffix1385 = some suffix1418 := by decide +kernel

private theorem ok_root_2_1_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r suffix1418 = some suffix1451 := by decide +kernel

private theorem ok_root_2_1_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l suffix1451 = some suffix1482 := by decide +kernel

private theorem ok_root_2_1_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_2_1_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l suffix1483 = some suffix1516 := by decide +kernel

private theorem ok_root_2_1_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r suffix1516 = some suffix1549 := by decide +kernel

private theorem ok_root_2_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.r suffix1072 = some suffix1549 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.l T3_2.r T4_1.l T5_8.r suffix1073 = some suffix1549
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_2_1_8_b21_b0
            · exact ok_root_2_1_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_2_1_8_b21_b2
            · exact ok_root_2_1_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_2_1_8_b21_b4
            · exact ok_root_2_1_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_1_8_b21_b6
            · exact ok_root_2_1_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
            · exact ok_root_2_1_8_b21_b8
            · exact ok_root_2_1_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_2_1_8_b21_b10
            · exact ok_root_2_1_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1156)
            · exact ok_root_2_1_8_b21_b12
            · exact ok_root_2_1_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_2_1_8_b21_b14
            · exact ok_root_2_1_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
            · exact ok_root_2_1_8_b21_b16
            · exact ok_root_2_1_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
            · exact ok_root_2_1_8_b21_b18
            · exact ok_root_2_1_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_2_1_8_b21_b20
            · exact ok_root_2_1_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_2_1_8_b21_b22
            · exact ok_root_2_1_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
            · exact ok_root_2_1_8_b21_b24
            · exact ok_root_2_1_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1418)
            · exact ok_root_2_1_8_b21_b26
            · exact ok_root_2_1_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_2_1_8_b21_b28
            · exact ok_root_2_1_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
            · exact ok_root_2_1_8_b21_b30
            · exact ok_root_2_1_8_b21_b31

private theorem ok_root_2_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_2.r T4_1.r T5_8.l suffix1549 = some suffix1710 := by decide +kernel

private theorem ok_root_2_1_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix1711 = some suffix1712 := by decide +kernel

private theorem ok_root_2_1_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix1712 = some suffix1713 := by decide +kernel

private theorem ok_root_2_1_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix1713 = some suffix1714 := by decide +kernel

private theorem ok_root_2_1_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix1714 = some suffix1714 := by decide +kernel

private theorem ok_root_2_1_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix1714 = some suffix1715 := by decide +kernel

private theorem ok_root_2_1_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_2_1_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix1716 = some suffix1717 := by decide +kernel

private theorem ok_root_2_1_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix1717 = some suffix1717 := by decide +kernel

private theorem ok_root_2_1_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_2_1_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_2_1_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix1719 = some suffix1719 := by decide +kernel

private theorem ok_root_2_1_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix1719 = some suffix1719 := by decide +kernel

private theorem ok_root_2_1_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix1719 = some suffix1720 := by decide +kernel

private theorem ok_root_2_1_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix1720 = some suffix1721 := by decide +kernel

private theorem ok_root_2_1_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix1721 = some suffix1722 := by decide +kernel

private theorem ok_root_2_1_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.l T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix1722 = some suffix1722 := by decide +kernel

private theorem ok_root_2_1_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.l suffix1722 = some suffix1755 := by decide +kernel

private theorem ok_root_2_1_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.r.l T5_8.r.r suffix1755 = some suffix1786 := by decide +kernel

private theorem ok_root_2_1_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.l suffix1786 = some suffix1787 := by decide +kernel

private theorem ok_root_2_1_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.l T4_1.r.r T5_8.r.r suffix1787 = some suffix1788 := by decide +kernel

private theorem ok_root_2_1_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.l suffix1788 = some suffix1821 := by decide +kernel

private theorem ok_root_2_1_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.r.l T5_8.r.r suffix1821 = some suffix1854 := by decide +kernel

private theorem ok_root_2_1_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.l suffix1854 = some suffix1855 := by decide +kernel

private theorem ok_root_2_1_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.l T3_2.r.r T4_1.r.r T5_8.r.r suffix1855 = some suffix1856 := by decide +kernel

private theorem ok_root_2_1_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.l suffix1856 = some suffix1889 := by decide +kernel

private theorem ok_root_2_1_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.r.l T5_8.r.r suffix1889 = some suffix1920 := by decide +kernel

private theorem ok_root_2_1_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.l suffix1920 = some suffix1921 := by decide +kernel

private theorem ok_root_2_1_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.l T4_1.r.r T5_8.r.r suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_2_1_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.l suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_2_1_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.r.l T5_8.r.r suffix1955 = some suffix1988 := by decide +kernel

private theorem ok_root_2_1_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.l suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_2_1_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_8.r.r T2_10.l.r T3_2.r.r T4_1.r.r T5_8.r.r suffix1989 = some suffix1990 := by decide +kernel

private theorem ok_root_2_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_2.r T4_1.r T5_8.r suffix1710 = some suffix1990 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.l T3_2.r T4_1.r T5_8.r suffix1711 = some suffix1990
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
            · exact ok_root_2_1_8_b23_b0
            · exact ok_root_2_1_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_2_1_8_b23_b2
            · exact ok_root_2_1_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
            · exact ok_root_2_1_8_b23_b4
            · exact ok_root_2_1_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
            · exact ok_root_2_1_8_b23_b6
            · exact ok_root_2_1_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_2_1_8_b23_b8
            · exact ok_root_2_1_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
            · exact ok_root_2_1_8_b23_b10
            · exact ok_root_2_1_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_2_1_8_b23_b12
            · exact ok_root_2_1_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_2_1_8_b23_b14
            · exact ok_root_2_1_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1856)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_2_1_8_b23_b16
            · exact ok_root_2_1_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1787)
            · exact ok_root_2_1_8_b23_b18
            · exact ok_root_2_1_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
            · exact ok_root_2_1_8_b23_b20
            · exact ok_root_2_1_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_2_1_8_b23_b22
            · exact ok_root_2_1_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
            · exact ok_root_2_1_8_b23_b24
            · exact ok_root_2_1_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
            · exact ok_root_2_1_8_b23_b26
            · exact ok_root_2_1_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_2_1_8_b23_b28
            · exact ok_root_2_1_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_2_1_8_b23_b30
            · exact ok_root_2_1_8_b23_b31

private theorem ok_root_2_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_2.l T4_1.l T5_8.l suffix1990 = some suffix1991 := by decide +kernel

private theorem ok_root_2_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.l T4_1.l T5_8.r suffix1991 = some suffix1992 := by decide +kernel

private theorem ok_root_2_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_2.l T4_1.r T5_8.l suffix1992 = some suffix1993 := by decide +kernel

private theorem ok_root_2_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.l T4_1.r T5_8.r suffix1993 = some suffix1996 := by decide +kernel

private theorem ok_root_2_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_2.r T4_1.l T5_8.l suffix1996 = some suffix2003 := by decide +kernel

private theorem ok_root_2_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.r T4_1.l T5_8.r suffix2003 = some suffix2049 := by decide +kernel

private theorem ok_root_2_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_2.r T4_1.r T5_8.l suffix2049 = some suffix2052 := by decide +kernel

private theorem ok_root_2_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_2.r T4_1.r T5_8.r suffix2052 = some suffix2069 := by decide +kernel

private theorem ok_root_2_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_1.v).add T5_8.v) T1_8 T2_10 T3_2 T4_1 T5_8 suffix130 = some suffix2069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_2 T4_1 T5_8 suffix131 = some suffix2069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_1_8_b0
            · exact ok_root_2_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix142)
            · exact ok_root_2_1_8_b2
            · exact ok_root_2_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_1_8_b4
            · exact ok_root_2_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
            · exact ok_root_2_1_8_b6
            · exact ok_root_2_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_1_8_b8
            · exact ok_root_2_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_1_8_b10
            · exact ok_root_2_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_1_8_b12
            · exact ok_root_2_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
            · exact ok_root_2_1_8_b14
            · exact ok_root_2_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix355)
            · exact ok_root_2_1_8_b16
            · exact ok_root_2_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_2_1_8_b18
            · exact ok_root_2_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_2_1_8_b20
            · exact ok_root_2_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_2_1_8_b22
            · exact ok_root_2_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
            · exact ok_root_2_1_8_b24
            · exact ok_root_2_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1993)
            · exact ok_root_2_1_8_b26
            · exact ok_root_2_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_2_1_8_b28
            · exact ok_root_2_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2052)
            · exact ok_root_2_1_8_b30
            · exact ok_root_2_1_8_b31

private theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix2069 = some suffix2100 := by decide +kernel

private theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix2100 = some suffix2100 := by decide +kernel

private theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix2100 = some suffix2100 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix115 = some suffix2100 := by
  have h12 : allH [] run_root_2_1 suffix2100 = some suffix2100 := rfl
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

private theorem ok_root_2_2 : run_root_2 T4_2 suffix2100 = some suffix2108 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix2108 = some suffix2108 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2108 = some suffix2108 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2108 = some suffix2108 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2108 = some suffix2108 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2108 = some suffix2110 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2110 = some suffix2110 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2110 = some suffix2111 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2111 = some suffix2117 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2117 = some suffix2128 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix52 = some suffix2128 := by
  have h12 : allH [] run_root_2 suffix2128 = some suffix2128 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add v.v) T1_8 T2_10 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2128 = some suffix2135 := by decide +kernel

private noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add T4_1.v).add v.v) T1_8 T2_10 T3_3 T4_1 v

private theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix2135 = some suffix2135 := by decide +kernel

private theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix2135 = some suffix2136 := by decide +kernel

private theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.l suffix2137 = some suffix2137 := by decide +kernel

private theorem ok_root_3_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.l T5_8.r suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.l T4_1.r T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.l T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.l T3_3.r T4_1.r T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.l T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.l T4_1.r T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.l T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.l suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.l T2_10.r T3_3.r T4_1.r T5_8.r suffix2138 = some suffix2138 := by decide +kernel

private theorem ok_root_3_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.l suffix2138 = some suffix2176 := by decide +kernel

private theorem ok_root_3_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.l T5_8.r suffix2176 = some suffix2318 := by decide +kernel

private theorem ok_root_3_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.l suffix2318 = some suffix2357 := by decide +kernel

private theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.l T4_1.r T5_8.r suffix2357 = some suffix2505 := by decide +kernel

private theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.l suffix2505 = some suffix2505 := by decide +kernel

private theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.l T5_8.r suffix2505 = some suffix2506 := by decide +kernel

private theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.l suffix2506 = some suffix2506 := by decide +kernel

private theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.l T3_3.r T4_1.r T5_8.r suffix2506 = some suffix2507 := by decide +kernel

private theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.l suffix2507 = some suffix2508 := by decide +kernel

private theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.l T5_8.r suffix2508 = some suffix2521 := by decide +kernel

private theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.l suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.l T4_1.r T5_8.r suffix2522 = some suffix2532 := by decide +kernel

private theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.l suffix2532 = some suffix2532 := by decide +kernel

private theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.l T5_8.r suffix2532 = some suffix2532 := by decide +kernel

private theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.l suffix2532 = some suffix2532 := by decide +kernel

private theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_8.r T2_10.r T3_3.r T4_1.r T5_8.r suffix2532 = some suffix2533 := by decide +kernel

private theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_8 T2_10 T3_3 T4_1 T5_8 suffix2136 = some suffix2533 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_3 T4_1 T5_8 suffix2137 = some suffix2533
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2176)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

private theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix2533 = some suffix2564 := by decide +kernel

private theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix2564 = some suffix2564 := by decide +kernel

private theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix2564 = some suffix2564 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix2135 = some suffix2564 := by
  have h12 : allH [] run_root_3_1 suffix2564 = some suffix2564 := rfl
  have h11 := prepend (f := run_root_3_1) ok_root_3_1_11 h12
  have h10 := prepend (f := run_root_3_1) ok_root_3_1_10 h11
  have h9 := prepend (f := run_root_3_1) ok_root_3_1_9 h10
  have h8 := prepend (f := run_root_3_1) ok_root_3_1_8 h9
  have h7 := prepend (f := run_root_3_1) ok_root_3_1_7 h8
  have h6 := prepend (f := run_root_3_1) ok_root_3_1_6 h7
  have h5 := prepend (f := run_root_3_1) ok_root_3_1_5 h6
  have h4 := prepend (f := run_root_3_1) ok_root_3_1_4 h5
  have h3 := prepend (f := run_root_3_1) ok_root_3_1_3 h4
  have h2 := prepend (f := run_root_3_1) ok_root_3_1_2 h3
  have h1 := prepend (f := run_root_3_1) ok_root_3_1_1 h2
  have h0 := prepend (f := run_root_3_1) ok_root_3_1_0 h1
  exact h0

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2564 = some suffix2573 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2573 = some suffix2573 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix2573 = some suffix2573 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix2573 = some suffix2573 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2573 = some suffix2578 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2578 = some suffix2595 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2595 = some suffix2596 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2596 = some suffix2596 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2596 = some suffix2597 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2597 = some suffix2599 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2128 = some suffix2599 := by
  have h12 : allH [] run_root_3 suffix2599 = some suffix2599 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add v.v) T1_8 T2_10 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2599 = some suffix2599 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2599 = some suffix2601 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2601 = some suffix2603 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2603 = some suffix2603 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2603 = some suffix2603 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2603 = some suffix2603 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2603 = some suffix2631 := by decide +kernel

private noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add T4_7.v).add v.v) T1_8 T2_10 T3_4 T4_7 v

private theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix2631 = some suffix2631 := by decide +kernel

private theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix2632 = some suffix2641 := by decide +kernel

private theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.l suffix2642 = some suffix2649 := by decide +kernel

private theorem ok_root_4_7_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.l T5_6.r suffix2649 = some suffix2652 := by decide +kernel

private theorem ok_root_4_7_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.l suffix2652 = some suffix2653 := by decide +kernel

private theorem ok_root_4_7_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.l T4_7.r T5_6.r suffix2653 = some suffix2653 := by decide +kernel

private theorem ok_root_4_7_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.l suffix2653 = some suffix2657 := by decide +kernel

private theorem ok_root_4_7_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.l T5_6.r suffix2657 = some suffix2658 := by decide +kernel

private theorem ok_root_4_7_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.l suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_4_7_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_4.r T4_7.r T5_6.r suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.l suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.l T5_6.r suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.l suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.l T4_7.r T5_6.r suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.l suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.l T5_6.r suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.l suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_4.r T4_7.r T5_6.r suffix2660 = some suffix2660 := by decide +kernel

private theorem ok_root_4_7_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.l suffix2660 = some suffix2787 := by decide +kernel

private theorem ok_root_4_7_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.l T5_6.r suffix2787 = some suffix2992 := by decide +kernel

private theorem ok_root_4_7_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.l suffix2992 = some suffix3039 := by decide +kernel

private theorem ok_root_4_7_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.l T4_7.r T5_6.r suffix3039 = some suffix3139 := by decide +kernel

private theorem ok_root_4_7_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.l suffix3139 = some suffix3210 := by decide +kernel

private theorem ok_root_4_7_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.l T5_6.r suffix3210 = some suffix3351 := by decide +kernel

private theorem ok_root_4_7_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.l suffix3351 = some suffix3388 := by decide +kernel

private theorem ok_root_4_7_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_4.r T4_7.r T5_6.r suffix3388 = some suffix3473 := by decide +kernel

private theorem ok_root_4_7_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.l suffix3473 = some suffix3474 := by decide +kernel

private theorem ok_root_4_7_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.l T5_6.r suffix3474 = some suffix3475 := by decide +kernel

private theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.l suffix3475 = some suffix3476 := by decide +kernel

private theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.l T4_7.r T5_6.r suffix3476 = some suffix3477 := by decide +kernel

private theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.l suffix3477 = some suffix3478 := by decide +kernel

private theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.l T5_6.r suffix3478 = some suffix3479 := by decide +kernel

private theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.l suffix3479 = some suffix3480 := by decide +kernel

private theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_4.r T4_7.r T5_6.r suffix3480 = some suffix3481 := by decide +kernel

private theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_8 T2_10 T3_4 T4_7 T5_6 suffix2641 = some suffix3481 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_4 T4_7 T5_6 suffix2642 = some suffix3481
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2787)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3388)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3474)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3478)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

private theorem ok_root_4_7_7 : run_root_4_7 T5_7 suffix3481 = some suffix3555 := by decide +kernel

private theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix3555 = some suffix3555 := by decide +kernel

private theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix3555 = some suffix3555 := by decide +kernel

private theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix3555 = some suffix3555 := by decide +kernel

private theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix3555 = some suffix3555 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2631 = some suffix3555 := by
  have h12 : allH [] run_root_4_7 suffix3555 = some suffix3555 := rfl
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

private theorem ok_root_4_8 : run_root_4 T4_8 suffix3555 = some suffix3563 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix3563 = some suffix3563 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3563 = some suffix3563 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3563 = some suffix3563 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2599 = some suffix3563 := by
  have h12 : allH [] run_root_4 suffix3563 = some suffix3563 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3563 = some suffix3581 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3581 = some suffix3586 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3586 = some suffix3608 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3608 = some suffix3635 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3635 = some suffix3790 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add v.v) T1_8 T2_10 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix3790 = some suffix3790 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix3790 = some suffix3792 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix3792 = some suffix3797 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix3797 = some suffix3814 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix3814 = some suffix3888 := by decide +kernel

private noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add T4_5.v).add v.v) T1_8 T2_10 T3_10 T4_5 v

private theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix3888 = some suffix3888 := by decide +kernel

private theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix3888 = some suffix3888 := by decide +kernel

private theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix3888 = some suffix3888 := by decide +kernel

private theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix3888 = some suffix3888 := by decide +kernel

private theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix3888 = some suffix3888 := by decide +kernel

private theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix3888 = some suffix3896 := by decide +kernel

private theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.l suffix3897 = some suffix3913 := by decide +kernel

private theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.l T5_6.r suffix3913 = some suffix3920 := by decide +kernel

private theorem ok_root_10_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.l suffix3920 = some suffix3921 := by decide +kernel

private theorem ok_root_10_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.l T4_5.r T5_6.r suffix3921 = some suffix3922 := by decide +kernel

private theorem ok_root_10_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.l suffix3922 = some suffix3923 := by decide +kernel

private theorem ok_root_10_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.l T5_6.r suffix3923 = some suffix3924 := by decide +kernel

private theorem ok_root_10_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.l suffix3924 = some suffix3925 := by decide +kernel

private theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.l T3_10.r T4_5.r T5_6.r suffix3925 = some suffix3925 := by decide +kernel

private theorem ok_root_10_5_6_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.l suffix3926 = some suffix3927 := by decide +kernel

private theorem ok_root_10_5_6_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.r suffix3927 = some suffix3928 := by decide +kernel

private theorem ok_root_10_5_6_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.l suffix3928 = some suffix3929 := by decide +kernel

private theorem ok_root_10_5_6_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.r suffix3929 = some suffix3930 := by decide +kernel

private theorem ok_root_10_5_6_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.l suffix3930 = some suffix3931 := by decide +kernel

private theorem ok_root_10_5_6_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.r suffix3931 = some suffix3932 := by decide +kernel

private theorem ok_root_10_5_6_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.l suffix3932 = some suffix3933 := by decide +kernel

private theorem ok_root_10_5_6_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.r suffix3933 = some suffix3934 := by decide +kernel

private theorem ok_root_10_5_6_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.l suffix3934 = some suffix3935 := by decide +kernel

private theorem ok_root_10_5_6_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.r suffix3935 = some suffix3936 := by decide +kernel

private theorem ok_root_10_5_6_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.l suffix3936 = some suffix3937 := by decide +kernel

private theorem ok_root_10_5_6_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.r suffix3937 = some suffix3970 := by decide +kernel

private theorem ok_root_10_5_6_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.l suffix3970 = some suffix3971 := by decide +kernel

private theorem ok_root_10_5_6_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.r suffix3971 = some suffix3972 := by decide +kernel

private theorem ok_root_10_5_6_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.l.l suffix3972 = some suffix3973 := by decide +kernel

private theorem ok_root_10_5_6_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.l.r suffix3973 = some suffix4001 := by decide +kernel

private theorem ok_root_10_5_6_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.l suffix4001 = some suffix4002 := by decide +kernel

private theorem ok_root_10_5_6_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.l.r suffix4002 = some suffix4003 := by decide +kernel

private theorem ok_root_10_5_6_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.l suffix4003 = some suffix4008 := by decide +kernel

private theorem ok_root_10_5_6_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.l.r suffix4008 = some suffix4037 := by decide +kernel

private theorem ok_root_10_5_6_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.l suffix4037 = some suffix4038 := by decide +kernel

private theorem ok_root_10_5_6_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.l.r suffix4038 = some suffix4039 := by decide +kernel

private theorem ok_root_10_5_6_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.l suffix4039 = some suffix4040 := by decide +kernel

private theorem ok_root_10_5_6_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.l.r suffix4040 = some suffix4064 := by decide +kernel

private theorem ok_root_10_5_6_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.l suffix4064 = some suffix4065 := by decide +kernel

private theorem ok_root_10_5_6_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.l.r suffix4065 = some suffix4098 := by decide +kernel

private theorem ok_root_10_5_6_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.l suffix4098 = some suffix4099 := by decide +kernel

private theorem ok_root_10_5_6_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.l.r suffix4099 = some suffix4132 := by decide +kernel

private theorem ok_root_10_5_6_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.l suffix4132 = some suffix4133 := by decide +kernel

private theorem ok_root_10_5_6_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.l.r suffix4133 = some suffix4158 := by decide +kernel

private theorem ok_root_10_5_6_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.l.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.l.l suffix4158 = some suffix4159 := by decide +kernel

private theorem ok_root_10_5_6_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.l.r.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.l.r suffix4159 = some suffix4192 := by decide +kernel

private theorem ok_root_10_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_10.l T4_5.l T5_6.l suffix3925 = some suffix4192 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_10.r T3_10.l T4_5.l T5_6.l suffix3926 = some suffix4192
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4001)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
            · exact ok_root_10_5_6_b8_b0
            · exact ok_root_10_5_6_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_10_5_6_b8_b2
            · exact ok_root_10_5_6_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_10_5_6_b8_b4
            · exact ok_root_10_5_6_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_10_5_6_b8_b6
            · exact ok_root_10_5_6_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_10_5_6_b8_b8
            · exact ok_root_10_5_6_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_10_5_6_b8_b10
            · exact ok_root_10_5_6_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3971)
            · exact ok_root_10_5_6_b8_b12
            · exact ok_root_10_5_6_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
            · exact ok_root_10_5_6_b8_b14
            · exact ok_root_10_5_6_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
            · exact ok_root_10_5_6_b8_b16
            · exact ok_root_10_5_6_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4008)
            · exact ok_root_10_5_6_b8_b18
            · exact ok_root_10_5_6_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_10_5_6_b8_b20
            · exact ok_root_10_5_6_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
            · exact ok_root_10_5_6_b8_b22
            · exact ok_root_10_5_6_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
            · exact ok_root_10_5_6_b8_b24
            · exact ok_root_10_5_6_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_10_5_6_b8_b26
            · exact ok_root_10_5_6_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
            · exact ok_root_10_5_6_b8_b28
            · exact ok_root_10_5_6_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_10_5_6_b8_b30
            · exact ok_root_10_5_6_b8_b31

private theorem ok_root_10_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_10.l T4_5.l T5_6.r suffix4192 = some suffix4434 := by decide +kernel

private theorem ok_root_10_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_10.l T4_5.r T5_6.l suffix4434 = some suffix4592 := by decide +kernel

private theorem ok_root_10_5_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.r.l T5_6.r.l suffix4593 = some suffix4594 := by decide +kernel

private theorem ok_root_10_5_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.r.l T5_6.r.r suffix4594 = some suffix4595 := by decide +kernel

private theorem ok_root_10_5_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.r.r T5_6.r.l suffix4595 = some suffix4596 := by decide +kernel

private theorem ok_root_10_5_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.l T3_10.l.l T4_5.r.r T5_6.r.r suffix4596 = some suffix4596 := by decide +kernel

private theorem ok_root_10_5_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.r.l T5_6.r.l suffix4596 = some suffix4602 := by decide +kernel

private theorem ok_root_10_5_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.r.l T5_6.r.r suffix4602 = some suffix4602 := by decide +kernel

private theorem ok_root_10_5_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.r.r T5_6.r.l suffix4602 = some suffix4603 := by decide +kernel

private theorem ok_root_10_5_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.l T3_10.l.r T4_5.r.r T5_6.r.r suffix4603 = some suffix4603 := by decide +kernel

private theorem ok_root_10_5_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.r.l T5_6.r.l suffix4603 = some suffix4635 := by decide +kernel

private theorem ok_root_10_5_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.r.l T5_6.r.r suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_10_5_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.r.r T5_6.r.l suffix4636 = some suffix4637 := by decide +kernel

private theorem ok_root_10_5_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.r T3_10.l.l T4_5.r.r T5_6.r.r suffix4637 = some suffix4638 := by decide +kernel

private theorem ok_root_10_5_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.r.l T5_6.r.l suffix4638 = some suffix4668 := by decide +kernel

private theorem ok_root_10_5_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.r.l T5_6.r.r suffix4668 = some suffix4679 := by decide +kernel

private theorem ok_root_10_5_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.r.r T5_6.r.l suffix4679 = some suffix4695 := by decide +kernel

private theorem ok_root_10_5_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_10.r.r T3_10.l.r T4_5.r.r T5_6.r.r suffix4695 = some suffix4700 := by decide +kernel

private theorem ok_root_10_5_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.r.l T5_6.r.l suffix4700 = some suffix4701 := by decide +kernel

private theorem ok_root_10_5_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.r.l T5_6.r.r suffix4701 = some suffix4702 := by decide +kernel

private theorem ok_root_10_5_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.r.r T5_6.r.l suffix4702 = some suffix4703 := by decide +kernel

private theorem ok_root_10_5_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.l T3_10.l.l T4_5.r.r T5_6.r.r suffix4703 = some suffix4703 := by decide +kernel

private theorem ok_root_10_5_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.r.l T5_6.r.l suffix4703 = some suffix4719 := by decide +kernel

private theorem ok_root_10_5_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.r.l T5_6.r.r suffix4719 = some suffix4720 := by decide +kernel

private theorem ok_root_10_5_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.r.r T5_6.r.l suffix4720 = some suffix4721 := by decide +kernel

private theorem ok_root_10_5_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.l T3_10.l.r T4_5.r.r T5_6.r.r suffix4721 = some suffix4721 := by decide +kernel

private theorem ok_root_10_5_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.r.l T5_6.r.l suffix4721 = some suffix4754 := by decide +kernel

private theorem ok_root_10_5_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.r.l T5_6.r.r suffix4754 = some suffix4755 := by decide +kernel

private theorem ok_root_10_5_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.r.r T5_6.r.l suffix4755 = some suffix4779 := by decide +kernel

private theorem ok_root_10_5_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.r T3_10.l.l T4_5.r.r T5_6.r.r suffix4779 = some suffix4780 := by decide +kernel

private theorem ok_root_10_5_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.r.l T5_6.r.l suffix4780 = some suffix4813 := by decide +kernel

private theorem ok_root_10_5_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.r.l T5_6.r.r suffix4813 = some suffix4844 := by decide +kernel

private theorem ok_root_10_5_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.r.r T5_6.r.l suffix4844 = some suffix4869 := by decide +kernel

private theorem ok_root_10_5_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_10.r.r T3_10.l.r T4_5.r.r T5_6.r.r suffix4869 = some suffix4889 := by decide +kernel

private theorem ok_root_10_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_10.l T4_5.r T5_6.r suffix4592 = some suffix4889 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_10.r T3_10.l T4_5.r T5_6.r suffix4593 = some suffix4889
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_10_5_6_b11_b0
            · exact ok_root_10_5_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4596)
            · exact ok_root_10_5_6_b11_b2
            · exact ok_root_10_5_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_10_5_6_b11_b4
            · exact ok_root_10_5_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4603)
            · exact ok_root_10_5_6_b11_b6
            · exact ok_root_10_5_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
            · exact ok_root_10_5_6_b11_b8
            · exact ok_root_10_5_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
            · exact ok_root_10_5_6_b11_b10
            · exact ok_root_10_5_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4668)
            · exact ok_root_10_5_6_b11_b12
            · exact ok_root_10_5_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
            · exact ok_root_10_5_6_b11_b14
            · exact ok_root_10_5_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4701)
            · exact ok_root_10_5_6_b11_b16
            · exact ok_root_10_5_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_10_5_6_b11_b18
            · exact ok_root_10_5_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
            · exact ok_root_10_5_6_b11_b20
            · exact ok_root_10_5_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4721)
            · exact ok_root_10_5_6_b11_b22
            · exact ok_root_10_5_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_10_5_6_b11_b24
            · exact ok_root_10_5_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_10_5_6_b11_b26
            · exact ok_root_10_5_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4813)
            · exact ok_root_10_5_6_b11_b28
            · exact ok_root_10_5_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
            · exact ok_root_10_5_6_b11_b30
            · exact ok_root_10_5_6_b11_b31

private theorem ok_root_10_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_10.r T3_10.r T4_5.l T5_6.l suffix4889 = some suffix4898 := by decide +kernel

private theorem ok_root_10_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_10.r T3_10.r T4_5.l T5_6.r suffix4898 = some suffix4932 := by decide +kernel

private theorem ok_root_10_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_10.r T3_10.r T4_5.r T5_6.l suffix4932 = some suffix4939 := by decide +kernel

private theorem ok_root_10_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_10.r T3_10.r T4_5.r T5_6.r suffix4939 = some suffix5004 := by decide +kernel

private theorem ok_root_10_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.l T4_5.l T5_6.l suffix5004 = some suffix5009 := by decide +kernel

private theorem ok_root_10_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.l T4_5.l T5_6.r suffix5009 = some suffix5010 := by decide +kernel

private theorem ok_root_10_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.l T4_5.r T5_6.l suffix5010 = some suffix5011 := by decide +kernel

private theorem ok_root_10_5_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.l T4_5.r T5_6.r suffix5011 = some suffix5012 := by decide +kernel

private theorem ok_root_10_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.l suffix5012 = some suffix5013 := by decide +kernel

private theorem ok_root_10_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.l T5_6.r suffix5013 = some suffix5014 := by decide +kernel

private theorem ok_root_10_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.l suffix5014 = some suffix5014 := by decide +kernel

private theorem ok_root_10_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.l T3_10.r T4_5.r T5_6.r suffix5014 = some suffix5015 := by decide +kernel

private theorem ok_root_10_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.l suffix5015 = some suffix5160 := by decide +kernel

private theorem ok_root_10_5_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l suffix5161 = some suffix5162 := by decide +kernel

private theorem ok_root_10_5_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_10_5_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l suffix5163 = some suffix5178 := by decide +kernel

private theorem ok_root_10_5_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r suffix5178 = some suffix5179 := by decide +kernel

private theorem ok_root_10_5_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l suffix5179 = some suffix5180 := by decide +kernel

private theorem ok_root_10_5_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r suffix5180 = some suffix5181 := by decide +kernel

private theorem ok_root_10_5_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l suffix5181 = some suffix5182 := by decide +kernel

private theorem ok_root_10_5_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r suffix5182 = some suffix5183 := by decide +kernel

private theorem ok_root_10_5_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l suffix5183 = some suffix5216 := by decide +kernel

private theorem ok_root_10_5_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r suffix5216 = some suffix5217 := by decide +kernel

private theorem ok_root_10_5_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l suffix5217 = some suffix5250 := by decide +kernel

private theorem ok_root_10_5_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r suffix5250 = some suffix5251 := by decide +kernel

private theorem ok_root_10_5_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l suffix5251 = some suffix5284 := by decide +kernel

private theorem ok_root_10_5_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r suffix5284 = some suffix5285 := by decide +kernel

private theorem ok_root_10_5_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l suffix5285 = some suffix5318 := by decide +kernel

private theorem ok_root_10_5_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r suffix5318 = some suffix5351 := by decide +kernel

private theorem ok_root_10_5_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.l suffix5351 = some suffix5352 := by decide +kernel

private theorem ok_root_10_5_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.l T5_6.r.r suffix5352 = some suffix5352 := by decide +kernel

private theorem ok_root_10_5_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.l suffix5352 = some suffix5353 := by decide +kernel

private theorem ok_root_10_5_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.l T4_5.l.r T5_6.r.r suffix5353 = some suffix5354 := by decide +kernel

private theorem ok_root_10_5_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.l suffix5354 = some suffix5355 := by decide +kernel

private theorem ok_root_10_5_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.l T5_6.r.r suffix5355 = some suffix5356 := by decide +kernel

private theorem ok_root_10_5_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.l suffix5356 = some suffix5357 := by decide +kernel

private theorem ok_root_10_5_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.l T3_10.l.r T4_5.l.r T5_6.r.r suffix5357 = some suffix5358 := by decide +kernel

private theorem ok_root_10_5_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.l suffix5358 = some suffix5368 := by decide +kernel

private theorem ok_root_10_5_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.l T5_6.r.r suffix5368 = some suffix5369 := by decide +kernel

private theorem ok_root_10_5_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.l suffix5369 = some suffix5384 := by decide +kernel

private theorem ok_root_10_5_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.l T4_5.l.r T5_6.r.r suffix5384 = some suffix5385 := by decide +kernel

private theorem ok_root_10_5_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.l suffix5385 = some suffix5404 := by decide +kernel

private theorem ok_root_10_5_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.l T5_6.r.r suffix5404 = some suffix5405 := by decide +kernel

private theorem ok_root_10_5_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.l suffix5405 = some suffix5434 := by decide +kernel

private theorem ok_root_10_5_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_10.r.r T3_10.l.r T4_5.l.r T5_6.r.r suffix5434 = some suffix5463 := by decide +kernel

private theorem ok_root_10_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.r suffix5160 = some suffix5463 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_10.r T3_10.l T4_5.l T5_6.r suffix5161 = some suffix5463
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
            · exact ok_root_10_5_6_b25_b0
            · exact ok_root_10_5_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
            · exact ok_root_10_5_6_b25_b2
            · exact ok_root_10_5_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5180)
            · exact ok_root_10_5_6_b25_b4
            · exact ok_root_10_5_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_10_5_6_b25_b6
            · exact ok_root_10_5_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
            · exact ok_root_10_5_6_b25_b8
            · exact ok_root_10_5_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5250)
            · exact ok_root_10_5_6_b25_b10
            · exact ok_root_10_5_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5284)
            · exact ok_root_10_5_6_b25_b12
            · exact ok_root_10_5_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
            · exact ok_root_10_5_6_b25_b14
            · exact ok_root_10_5_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_10_5_6_b25_b16
            · exact ok_root_10_5_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_10_5_6_b25_b18
            · exact ok_root_10_5_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5355)
            · exact ok_root_10_5_6_b25_b20
            · exact ok_root_10_5_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_10_5_6_b25_b22
            · exact ok_root_10_5_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5368)
            · exact ok_root_10_5_6_b25_b24
            · exact ok_root_10_5_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5384)
            · exact ok_root_10_5_6_b25_b26
            · exact ok_root_10_5_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_10_5_6_b25_b28
            · exact ok_root_10_5_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
            · exact ok_root_10_5_6_b25_b30
            · exact ok_root_10_5_6_b25_b31

private theorem ok_root_10_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.l suffix5463 = some suffix5508 := by decide +kernel

private theorem ok_root_10_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.l T4_5.r T5_6.r suffix5508 = some suffix5753 := by decide +kernel

private theorem ok_root_10_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.l suffix5753 = some suffix5760 := by decide +kernel

private theorem ok_root_10_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.l T5_6.r suffix5760 = some suffix5845 := by decide +kernel

private theorem ok_root_10_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.l suffix5845 = some suffix5857 := by decide +kernel

private theorem ok_root_10_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_10.r T3_10.r T4_5.r T5_6.r suffix5857 = some suffix5970 := by decide +kernel

private theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_8 T2_10 T3_10 T4_5 T5_6 suffix3896 = some suffix5970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_10 T3_10 T4_5 T5_6 suffix3897 = some suffix5970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3921)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3925)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5857)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

private theorem ok_root_10_5_7 : run_root_10_5 T5_7 suffix5970 = some suffix6014 := by decide +kernel

private theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix6014 = some suffix6014 := by decide +kernel

private theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix6014 = some suffix6014 := by decide +kernel

private theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix6014 = some suffix6014 := by decide +kernel

private theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix6014 = some suffix6014 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix3888 = some suffix6014 := by
  have h12 : allH [] run_root_10_5 suffix6014 = some suffix6014 := rfl
  have h11 := prepend (f := run_root_10_5) ok_root_10_5_11 h12
  have h10 := prepend (f := run_root_10_5) ok_root_10_5_10 h11
  have h9 := prepend (f := run_root_10_5) ok_root_10_5_9 h10
  have h8 := prepend (f := run_root_10_5) ok_root_10_5_8 h9
  have h7 := prepend (f := run_root_10_5) ok_root_10_5_7 h8
  have h6 := prepend (f := run_root_10_5) ok_root_10_5_6 h7
  have h5 := prepend (f := run_root_10_5) ok_root_10_5_5 h6
  have h4 := prepend (f := run_root_10_5) ok_root_10_5_4 h5
  have h3 := prepend (f := run_root_10_5) ok_root_10_5_3 h4
  have h2 := prepend (f := run_root_10_5) ok_root_10_5_2 h3
  have h1 := prepend (f := run_root_10_5) ok_root_10_5_1 h2
  have h0 := prepend (f := run_root_10_5) ok_root_10_5_0 h1
  exact h0

private theorem ok_root_10_6 : run_root_10 T4_6 suffix6014 = some suffix6039 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix6039 = some suffix6040 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix6040 = some suffix6040 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix3790 = some suffix6040 := by
  have h12 : allH [] run_root_10 suffix6040 = some suffix6040 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix6040 = some suffix6059 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_10.v) T1_8 T2_10 L3 L4 L5 suffix0 = some suffix6059 := by
  have h12 : allH [] run_root suffix6059 = some suffix6059 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_10 L3 L4 L5 hs_8_10 = true := by
  rw [Replay08_10.original]
  exact Replay08_10.checked
#print axioms sub2_8_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
