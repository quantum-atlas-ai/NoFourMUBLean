import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_9.v).add v.v) T1_9 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix23 = some suffix62 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_2.v).add v.v) T1_9 T2_9 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix62 = some suffix70 := by decide +kernel

private noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_2.v).add T4_1.v).add v.v) T1_9 T2_9 T3_2 T4_1 v

private theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix70 = some suffix70 := by decide +kernel

private theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix70 = some suffix71 := by decide +kernel

private theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix71 = some suffix72 := by decide +kernel

private theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix72 = some suffix73 := by decide +kernel

private theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix73 = some suffix140 := by decide +kernel

private theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.l suffix141 = some suffix145 := by decide +kernel

private theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.l T5_8.r suffix145 = some suffix145 := by decide +kernel

private theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.l suffix145 = some suffix146 := by decide +kernel

private theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.l T4_1.r T5_8.r suffix146 = some suffix147 := by decide +kernel

private theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.l suffix147 = some suffix150 := by decide +kernel

private theorem ok_root_2_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.l T5_8.r suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_2_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.l suffix150 = some suffix151 := by decide +kernel

private theorem ok_root_2_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_2.r T4_1.r T5_8.r suffix151 = some suffix152 := by decide +kernel

private theorem ok_root_2_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.l suffix152 = some suffix321 := by decide +kernel

private theorem ok_root_2_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.l T5_8.r suffix321 = some suffix355 := by decide +kernel

private theorem ok_root_2_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.l suffix355 = some suffix517 := by decide +kernel

private theorem ok_root_2_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.l T4_1.r T5_8.r suffix517 = some suffix588 := by decide +kernel

private theorem ok_root_2_1_8_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix589 = some suffix591 := by decide +kernel

private theorem ok_root_2_1_8_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_2_1_8_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix592 = some suffix609 := by decide +kernel

private theorem ok_root_2_1_8_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix609 = some suffix634 := by decide +kernel

private theorem ok_root_2_1_8_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_2_1_8_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_2_1_8_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix636 = some suffix642 := by decide +kernel

private theorem ok_root_2_1_8_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix642 = some suffix656 := by decide +kernel

private theorem ok_root_2_1_8_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix656 = some suffix671 := by decide +kernel

private theorem ok_root_2_1_8_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix671 = some suffix696 := by decide +kernel

private theorem ok_root_2_1_8_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix696 = some suffix729 := by decide +kernel

private theorem ok_root_2_1_8_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix729 = some suffix762 := by decide +kernel

private theorem ok_root_2_1_8_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix762 = some suffix767 := by decide +kernel

private theorem ok_root_2_1_8_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix767 = some suffix783 := by decide +kernel

private theorem ok_root_2_1_8_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix783 = some suffix810 := by decide +kernel

private theorem ok_root_2_1_8_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix810 = some suffix843 := by decide +kernel

private theorem ok_root_2_1_8_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.l suffix843 = some suffix843 := by decide +kernel

private theorem ok_root_2_1_8_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.l T5_8.l.r suffix843 = some suffix843 := by decide +kernel

private theorem ok_root_2_1_8_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.l suffix843 = some suffix844 := by decide +kernel

private theorem ok_root_2_1_8_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.l.r T5_8.l.r suffix844 = some suffix845 := by decide +kernel

private theorem ok_root_2_1_8_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.l suffix845 = some suffix845 := by decide +kernel

private theorem ok_root_2_1_8_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.l T5_8.l.r suffix845 = some suffix845 := by decide +kernel

private theorem ok_root_2_1_8_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.l suffix845 = some suffix846 := by decide +kernel

private theorem ok_root_2_1_8_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.l.r T5_8.l.r suffix846 = some suffix847 := by decide +kernel

private theorem ok_root_2_1_8_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.l suffix847 = some suffix848 := by decide +kernel

private theorem ok_root_2_1_8_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.l T5_8.l.r suffix848 = some suffix849 := by decide +kernel

private theorem ok_root_2_1_8_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.l suffix849 = some suffix866 := by decide +kernel

private theorem ok_root_2_1_8_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.l.r T5_8.l.r suffix866 = some suffix893 := by decide +kernel

private theorem ok_root_2_1_8_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.l suffix893 = some suffix894 := by decide +kernel

private theorem ok_root_2_1_8_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.l T5_8.l.r suffix894 = some suffix895 := by decide +kernel

private theorem ok_root_2_1_8_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.l suffix895 = some suffix896 := by decide +kernel

private theorem ok_root_2_1_8_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.l.r T5_8.l.r suffix896 = some suffix916 := by decide +kernel

private theorem ok_root_2_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.l suffix588 = some suffix916 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.l suffix589 = some suffix916
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_1_8_b12_b0
            · exact ok_root_2_1_8_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_2_1_8_b12_b2
            · exact ok_root_2_1_8_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_1_8_b12_b4
            · exact ok_root_2_1_8_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_2_1_8_b12_b6
            · exact ok_root_2_1_8_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_2_1_8_b12_b8
            · exact ok_root_2_1_8_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_2_1_8_b12_b10
            · exact ok_root_2_1_8_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_2_1_8_b12_b12
            · exact ok_root_2_1_8_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_1_8_b12_b14
            · exact ok_root_2_1_8_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix847)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_2_1_8_b12_b16
            · exact ok_root_2_1_8_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
            · exact ok_root_2_1_8_b12_b18
            · exact ok_root_2_1_8_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_2_1_8_b12_b20
            · exact ok_root_2_1_8_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_2_1_8_b12_b22
            · exact ok_root_2_1_8_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
            · exact ok_root_2_1_8_b12_b24
            · exact ok_root_2_1_8_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
            · exact ok_root_2_1_8_b12_b26
            · exact ok_root_2_1_8_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_2_1_8_b12_b28
            · exact ok_root_2_1_8_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_2_1_8_b12_b30
            · exact ok_root_2_1_8_b12_b31

private theorem ok_root_2_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.r T4_1.l T5_8.r suffix916 = some suffix1070 := by decide +kernel

private theorem ok_root_2_1_8_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.l suffix1071 = some suffix1096 := by decide +kernel

private theorem ok_root_2_1_8_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.r suffix1096 = some suffix1127 := by decide +kernel

private theorem ok_root_2_1_8_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.l suffix1127 = some suffix1128 := by decide +kernel

private theorem ok_root_2_1_8_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.r suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_2_1_8_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.l suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_2_1_8_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.r suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_2_1_8_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.l suffix1131 = some suffix1132 := by decide +kernel

private theorem ok_root_2_1_8_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.r suffix1132 = some suffix1133 := by decide +kernel

private theorem ok_root_2_1_8_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.l suffix1133 = some suffix1166 := by decide +kernel

private theorem ok_root_2_1_8_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.r suffix1166 = some suffix1199 := by decide +kernel

private theorem ok_root_2_1_8_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.l suffix1199 = some suffix1200 := by decide +kernel

private theorem ok_root_2_1_8_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.r suffix1200 = some suffix1233 := by decide +kernel

private theorem ok_root_2_1_8_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.l suffix1233 = some suffix1264 := by decide +kernel

private theorem ok_root_2_1_8_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.r suffix1264 = some suffix1297 := by decide +kernel

private theorem ok_root_2_1_8_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.l suffix1297 = some suffix1298 := by decide +kernel

private theorem ok_root_2_1_8_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.r suffix1298 = some suffix1329 := by decide +kernel

private theorem ok_root_2_1_8_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.l suffix1329 = some suffix1330 := by decide +kernel

private theorem ok_root_2_1_8_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_8.l.r suffix1330 = some suffix1331 := by decide +kernel

private theorem ok_root_2_1_8_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.l suffix1331 = some suffix1332 := by decide +kernel

private theorem ok_root_2_1_8_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_8.l.r suffix1332 = some suffix1333 := by decide +kernel

private theorem ok_root_2_1_8_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.l suffix1333 = some suffix1334 := by decide +kernel

private theorem ok_root_2_1_8_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_8.l.r suffix1334 = some suffix1335 := by decide +kernel

private theorem ok_root_2_1_8_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.l suffix1335 = some suffix1336 := by decide +kernel

private theorem ok_root_2_1_8_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_8.l.r suffix1336 = some suffix1337 := by decide +kernel

private theorem ok_root_2_1_8_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.l suffix1337 = some suffix1370 := by decide +kernel

private theorem ok_root_2_1_8_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_8.l.r suffix1370 = some suffix1403 := by decide +kernel

private theorem ok_root_2_1_8_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.l suffix1403 = some suffix1404 := by decide +kernel

private theorem ok_root_2_1_8_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_8.l.r suffix1404 = some suffix1437 := by decide +kernel

private theorem ok_root_2_1_8_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.l suffix1437 = some suffix1466 := by decide +kernel

private theorem ok_root_2_1_8_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_8.l.r suffix1466 = some suffix1499 := by decide +kernel

private theorem ok_root_2_1_8_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.l suffix1499 = some suffix1500 := by decide +kernel

private theorem ok_root_2_1_8_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.l.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_8.l.r suffix1500 = some suffix1533 := by decide +kernel

private theorem ok_root_2_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_2.r T4_1.r T5_8.l suffix1070 = some suffix1533 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_2.r T4_1.r T5_8.l suffix1071 = some suffix1533
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_2_1_8_b14_b0
            · exact ok_root_2_1_8_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_2_1_8_b14_b2
            · exact ok_root_2_1_8_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_2_1_8_b14_b4
            · exact ok_root_2_1_8_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_2_1_8_b14_b6
            · exact ok_root_2_1_8_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
            · exact ok_root_2_1_8_b14_b8
            · exact ok_root_2_1_8_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1200)
            · exact ok_root_2_1_8_b14_b10
            · exact ok_root_2_1_8_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_2_1_8_b14_b12
            · exact ok_root_2_1_8_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_2_1_8_b14_b14
            · exact ok_root_2_1_8_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_2_1_8_b14_b16
            · exact ok_root_2_1_8_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_2_1_8_b14_b18
            · exact ok_root_2_1_8_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_2_1_8_b14_b20
            · exact ok_root_2_1_8_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_2_1_8_b14_b22
            · exact ok_root_2_1_8_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_2_1_8_b14_b24
            · exact ok_root_2_1_8_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
            · exact ok_root_2_1_8_b14_b26
            · exact ok_root_2_1_8_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
            · exact ok_root_2_1_8_b14_b28
            · exact ok_root_2_1_8_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1500)
            · exact ok_root_2_1_8_b14_b30
            · exact ok_root_2_1_8_b14_b31

private theorem ok_root_2_1_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.r.l suffix1534 = some suffix1535 := by decide +kernel

private theorem ok_root_2_1_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.l T5_8.r.r suffix1535 = some suffix1536 := by decide +kernel

private theorem ok_root_2_1_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.r.l suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_2_1_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.l T3_2.r.l T4_1.r.r T5_8.r.r suffix1537 = some suffix1537 := by decide +kernel

private theorem ok_root_2_1_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.r.l suffix1537 = some suffix1538 := by decide +kernel

private theorem ok_root_2_1_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.l T5_8.r.r suffix1538 = some suffix1539 := by decide +kernel

private theorem ok_root_2_1_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.r.l suffix1539 = some suffix1540 := by decide +kernel

private theorem ok_root_2_1_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.l T3_2.r.r T4_1.r.r T5_8.r.r suffix1540 = some suffix1540 := by decide +kernel

private theorem ok_root_2_1_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.r.l suffix1540 = some suffix1573 := by decide +kernel

private theorem ok_root_2_1_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.l T5_8.r.r suffix1573 = some suffix1574 := by decide +kernel

private theorem ok_root_2_1_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.r.l suffix1574 = some suffix1605 := by decide +kernel

private theorem ok_root_2_1_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.r T3_2.r.l T4_1.r.r T5_8.r.r suffix1605 = some suffix1606 := by decide +kernel

private theorem ok_root_2_1_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.r.l suffix1606 = some suffix1639 := by decide +kernel

private theorem ok_root_2_1_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.l T5_8.r.r suffix1639 = some suffix1640 := by decide +kernel

private theorem ok_root_2_1_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.r.l suffix1640 = some suffix1673 := by decide +kernel

private theorem ok_root_2_1_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.l T2_9.r.r T3_2.r.r T4_1.r.r T5_8.r.r suffix1673 = some suffix1674 := by decide +kernel

private theorem ok_root_2_1_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_8.r.l suffix1674 = some suffix1675 := by decide +kernel

private theorem ok_root_2_1_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.l T5_8.r.r suffix1675 = some suffix1675 := by decide +kernel

private theorem ok_root_2_1_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_8.r.l suffix1675 = some suffix1676 := by decide +kernel

private theorem ok_root_2_1_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.l T3_2.r.l T4_1.r.r T5_8.r.r suffix1676 = some suffix1676 := by decide +kernel

private theorem ok_root_2_1_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_8.r.l suffix1676 = some suffix1677 := by decide +kernel

private theorem ok_root_2_1_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.l T5_8.r.r suffix1677 = some suffix1677 := by decide +kernel

private theorem ok_root_2_1_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_8.r.l suffix1677 = some suffix1678 := by decide +kernel

private theorem ok_root_2_1_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.l T3_2.r.r T4_1.r.r T5_8.r.r suffix1678 = some suffix1678 := by decide +kernel

private theorem ok_root_2_1_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_8.r.l suffix1678 = some suffix1709 := by decide +kernel

private theorem ok_root_2_1_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.l T5_8.r.r suffix1709 = some suffix1710 := by decide +kernel

private theorem ok_root_2_1_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_8.r.l suffix1710 = some suffix1735 := by decide +kernel

private theorem ok_root_2_1_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.r T3_2.r.l T4_1.r.r T5_8.r.r suffix1735 = some suffix1736 := by decide +kernel

private theorem ok_root_2_1_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_8.r.l suffix1736 = some suffix1769 := by decide +kernel

private theorem ok_root_2_1_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.l T5_8.r.r suffix1769 = some suffix1770 := by decide +kernel

private theorem ok_root_2_1_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_8.r.l suffix1770 = some suffix1803 := by decide +kernel

private theorem ok_root_2_1_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_9.l.r T2_9.r.r T3_2.r.r T4_1.r.r T5_8.r.r suffix1803 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_2.r T4_1.r T5_8.r suffix1533 = some suffix1804 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_2.r T4_1.r T5_8.r suffix1534 = some suffix1804
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1674)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1535)
            · exact ok_root_2_1_8_b15_b0
            · exact ok_root_2_1_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
            · exact ok_root_2_1_8_b15_b2
            · exact ok_root_2_1_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_2_1_8_b15_b4
            · exact ok_root_2_1_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1540)
            · exact ok_root_2_1_8_b15_b6
            · exact ok_root_2_1_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_2_1_8_b15_b8
            · exact ok_root_2_1_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1605)
            · exact ok_root_2_1_8_b15_b10
            · exact ok_root_2_1_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
            · exact ok_root_2_1_8_b15_b12
            · exact ok_root_2_1_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_2_1_8_b15_b14
            · exact ok_root_2_1_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1675)
            · exact ok_root_2_1_8_b15_b16
            · exact ok_root_2_1_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_2_1_8_b15_b18
            · exact ok_root_2_1_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_2_1_8_b15_b20
            · exact ok_root_2_1_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
            · exact ok_root_2_1_8_b15_b22
            · exact ok_root_2_1_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
            · exact ok_root_2_1_8_b15_b24
            · exact ok_root_2_1_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
            · exact ok_root_2_1_8_b15_b26
            · exact ok_root_2_1_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
            · exact ok_root_2_1_8_b15_b28
            · exact ok_root_2_1_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_2_1_8_b15_b30
            · exact ok_root_2_1_8_b15_b31

private theorem ok_root_2_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_2.l T4_1.l T5_8.l suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_2.l T4_1.l T5_8.r suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_2.l T4_1.r T5_8.l suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_2.l T4_1.r T5_8.r suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_2.r T4_1.l T5_8.l suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_2.r T4_1.l T5_8.r suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_2_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_2.r T4_1.r T5_8.l suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_2_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_2.r T4_1.r T5_8.r suffix1805 = some suffix1805 := by decide +kernel

private theorem ok_root_2_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_2.l T4_1.l T5_8.l suffix1805 = some suffix1806 := by decide +kernel

private theorem ok_root_2_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_2.l T4_1.l T5_8.r suffix1806 = some suffix1806 := by decide +kernel

private theorem ok_root_2_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_2.l T4_1.r T5_8.l suffix1806 = some suffix1811 := by decide +kernel

private theorem ok_root_2_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_2.l T4_1.r T5_8.r suffix1811 = some suffix1813 := by decide +kernel

private theorem ok_root_2_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_2.r T4_1.l T5_8.l suffix1813 = some suffix1818 := by decide +kernel

private theorem ok_root_2_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_2.r T4_1.l T5_8.r suffix1818 = some suffix1819 := by decide +kernel

private theorem ok_root_2_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_2.r T4_1.r T5_8.l suffix1819 = some suffix1857 := by decide +kernel

private theorem ok_root_2_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_2.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_2.r T4_1.r T5_8.r suffix1857 = some suffix1869 := by decide +kernel

private theorem ok_root_2_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_2.v).add T4_1.v).add T5_8.v) T1_9 T2_9 T3_2 T4_1 T5_8 suffix140 = some suffix1869 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_9 T3_2 T4_1 T5_8 suffix141 = some suffix1869
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix147)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix145)
            · exact ok_root_2_1_8_b0
            · exact ok_root_2_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix146)
            · exact ok_root_2_1_8_b2
            · exact ok_root_2_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix150)
            · exact ok_root_2_1_8_b4
            · exact ok_root_2_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix151)
            · exact ok_root_2_1_8_b6
            · exact ok_root_2_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
            · exact ok_root_2_1_8_b8
            · exact ok_root_2_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
            · exact ok_root_2_1_8_b10
            · exact ok_root_2_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_2_1_8_b12
            · exact ok_root_2_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_2_1_8_b14
            · exact ok_root_2_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_1_8_b16
            · exact ok_root_2_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_1_8_b18
            · exact ok_root_2_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_1_8_b20
            · exact ok_root_2_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
            · exact ok_root_2_1_8_b22
            · exact ok_root_2_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_2_1_8_b24
            · exact ok_root_2_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
            · exact ok_root_2_1_8_b26
            · exact ok_root_2_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1818)
            · exact ok_root_2_1_8_b28
            · exact ok_root_2_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1857)
            · exact ok_root_2_1_8_b30
            · exact ok_root_2_1_8_b31

private theorem ok_root_2_1_9 : run_root_2_1 T5_9 suffix1869 = some suffix1874 := by decide +kernel

private theorem ok_root_2_1_10 : run_root_2_1 T5_10 suffix1874 = some suffix1874 := by decide +kernel

private theorem ok_root_2_1_11 : run_root_2_1 T5_11 suffix1874 = some suffix1874 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix70 = some suffix1874 := by
  have h12 : allH [] run_root_2_1 suffix1874 = some suffix1874 := rfl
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

private theorem ok_root_2_2 : run_root_2 T4_2 suffix1874 = some suffix1914 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix1914 = some suffix1914 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix1914 = some suffix1914 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix1914 = some suffix1914 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1914 = some suffix1915 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1915 = some suffix1918 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1918 = some suffix1918 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1918 = some suffix1919 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1919 = some suffix1921 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1921 = some suffix1923 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix62 = some suffix1923 := by
  have h12 : allH [] run_root_2 suffix1923 = some suffix1923 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add v.v) T1_9 T2_9 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1923 = some suffix1925 := by decide +kernel

private noncomputable def run_root_3_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add T4_1.v).add v.v) T1_9 T2_9 T3_3 T4_1 v

private theorem ok_root_3_1_0 : run_root_3_1 T5_0 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_1 : run_root_3_1 T5_1 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_2 : run_root_3_1 T5_2 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_3 : run_root_3_1 T5_3 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_4 : run_root_3_1 T5_4 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_5 : run_root_3_1 T5_5 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_6 : run_root_3_1 T5_6 suffix1925 = some suffix1925 := by decide +kernel

private theorem ok_root_3_1_7 : run_root_3_1 T5_7 suffix1925 = some suffix1929 := by decide +kernel

private theorem ok_root_3_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.l suffix1930 = some suffix1930 := by decide +kernel

private theorem ok_root_3_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.l T5_8.r suffix1930 = some suffix1930 := by decide +kernel

private theorem ok_root_3_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.l suffix1930 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.l T4_1.r T5_8.r suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.l suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.l T5_8.r suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.l suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.l T3_3.r T4_1.r T5_8.r suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_3_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.l suffix1931 = some suffix1976 := by decide +kernel

private theorem ok_root_3_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.l T5_8.r suffix1976 = some suffix2012 := by decide +kernel

private theorem ok_root_3_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.l suffix2012 = some suffix2141 := by decide +kernel

private theorem ok_root_3_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.l T4_1.r T5_8.r suffix2141 = some suffix2285 := by decide +kernel

private theorem ok_root_3_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.l suffix2285 = some suffix2285 := by decide +kernel

private theorem ok_root_3_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.l T5_8.r suffix2285 = some suffix2286 := by decide +kernel

private theorem ok_root_3_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.l suffix2286 = some suffix2287 := by decide +kernel

private theorem ok_root_3_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_9.r T3_3.r T4_1.r T5_8.r suffix2287 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.l suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.l T5_8.r suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.l suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.l T4_1.r T5_8.r suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.l suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.l T5_8.r suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.l suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.l T3_3.r T4_1.r T5_8.r suffix2288 = some suffix2288 := by decide +kernel

private theorem ok_root_3_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.l suffix2288 = some suffix2290 := by decide +kernel

private theorem ok_root_3_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.l T5_8.r suffix2290 = some suffix2291 := by decide +kernel

private theorem ok_root_3_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.l suffix2291 = some suffix2305 := by decide +kernel

private theorem ok_root_3_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.l T4_1.r T5_8.r suffix2305 = some suffix2320 := by decide +kernel

private theorem ok_root_3_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.l suffix2320 = some suffix2320 := by decide +kernel

private theorem ok_root_3_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.l.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.l T5_8.r suffix2320 = some suffix2320 := by decide +kernel

private theorem ok_root_3_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.l.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.l suffix2320 = some suffix2321 := by decide +kernel

private theorem ok_root_3_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_3.r.v).add T4_1.r.v).add T5_8.r.v) T1_9.r T2_9.r T3_3.r T4_1.r T5_8.r suffix2321 = some suffix2322 := by decide +kernel

private theorem ok_root_3_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_3.v).add T4_1.v).add T5_8.v) T1_9 T2_9 T3_3 T4_1 T5_8 suffix1929 = some suffix2322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_9 T3_3 T4_1 T5_8 suffix1930 = some suffix2322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_3_1_8_b0
            · exact ok_root_3_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b2
            · exact ok_root_3_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b4
            · exact ok_root_3_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_3_1_8_b6
            · exact ok_root_3_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_3_1_8_b8
            · exact ok_root_3_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_3_1_8_b10
            · exact ok_root_3_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_3_1_8_b12
            · exact ok_root_3_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2287)
            · exact ok_root_3_1_8_b14
            · exact ok_root_3_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b16
            · exact ok_root_3_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b18
            · exact ok_root_3_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b20
            · exact ok_root_3_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2288)
            · exact ok_root_3_1_8_b22
            · exact ok_root_3_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_3_1_8_b24
            · exact ok_root_3_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
            · exact ok_root_3_1_8_b26
            · exact ok_root_3_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_3_1_8_b28
            · exact ok_root_3_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2321)
            · exact ok_root_3_1_8_b30
            · exact ok_root_3_1_8_b31

private theorem ok_root_3_1_9 : run_root_3_1 T5_9 suffix2322 = some suffix2327 := by decide +kernel

private theorem ok_root_3_1_10 : run_root_3_1 T5_10 suffix2327 = some suffix2327 := by decide +kernel

private theorem ok_root_3_1_11 : run_root_3_1 T5_11 suffix2327 = some suffix2327 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1925 = some suffix2327 := by
  have h12 : allH [] run_root_3_1 suffix2327 = some suffix2327 := rfl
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

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2327 = some suffix2365 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix2366 = some suffix2366 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix2366 = some suffix2366 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2366 = some suffix2373 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2373 = some suffix2484 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2484 = some suffix2493 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2493 = some suffix2493 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2494 = some suffix2495 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1923 = some suffix2495 := by
  have h12 : allH [] run_root_3 suffix2495 = some suffix2495 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add v.v) T1_9 T2_9 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2495 = some suffix2496 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2496 = some suffix2499 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2499 = some suffix2501 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2501 = some suffix2502 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2502 = some suffix2504 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2504 = some suffix2555 := by decide +kernel

private noncomputable def run_root_4_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add T4_7.v).add v.v) T1_9 T2_9 T3_4 T4_7 v

private theorem ok_root_4_7_0 : run_root_4_7 T5_0 suffix2555 = some suffix2555 := by decide +kernel

private theorem ok_root_4_7_1 : run_root_4_7 T5_1 suffix2555 = some suffix2555 := by decide +kernel

private theorem ok_root_4_7_2 : run_root_4_7 T5_2 suffix2555 = some suffix2555 := by decide +kernel

private theorem ok_root_4_7_3 : run_root_4_7 T5_3 suffix2555 = some suffix2555 := by decide +kernel

private theorem ok_root_4_7_4 : run_root_4_7 T5_4 suffix2555 = some suffix2555 := by decide +kernel

private theorem ok_root_4_7_5 : run_root_4_7 T5_5 suffix2555 = some suffix2564 := by decide +kernel

private theorem ok_root_4_7_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_6.l suffix2565 = some suffix2681 := by decide +kernel

private theorem ok_root_4_7_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l suffix2682 = some suffix2683 := by decide +kernel

private theorem ok_root_4_7_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r suffix2683 = some suffix2684 := by decide +kernel

private theorem ok_root_4_7_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.l suffix2684 = some suffix2697 := by decide +kernel

private theorem ok_root_4_7_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.r suffix2697 = some suffix2698 := by decide +kernel

private theorem ok_root_4_7_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.l suffix2698 = some suffix2699 := by decide +kernel

private theorem ok_root_4_7_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.r suffix2699 = some suffix2700 := by decide +kernel

private theorem ok_root_4_7_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.l suffix2700 = some suffix2721 := by decide +kernel

private theorem ok_root_4_7_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.r suffix2721 = some suffix2745 := by decide +kernel

private theorem ok_root_4_7_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.l suffix2745 = some suffix2746 := by decide +kernel

private theorem ok_root_4_7_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.r suffix2746 = some suffix2747 := by decide +kernel

private theorem ok_root_4_7_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.l suffix2747 = some suffix2780 := by decide +kernel

private theorem ok_root_4_7_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.r suffix2780 = some suffix2812 := by decide +kernel

private theorem ok_root_4_7_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.l suffix2812 = some suffix2845 := by decide +kernel

private theorem ok_root_4_7_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.r suffix2845 = some suffix2872 := by decide +kernel

private theorem ok_root_4_7_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.l suffix2872 = some suffix2905 := by decide +kernel

private theorem ok_root_4_7_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.r suffix2905 = some suffix2938 := by decide +kernel

private theorem ok_root_4_7_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.l suffix2938 = some suffix2939 := by decide +kernel

private theorem ok_root_4_7_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.l T3_4.l.l T4_7.l.l T5_6.r.r suffix2939 = some suffix2939 := by decide +kernel

private theorem ok_root_4_7_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.l suffix2939 = some suffix2940 := by decide +kernel

private theorem ok_root_4_7_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.l T3_4.l.l T4_7.l.r T5_6.r.r suffix2940 = some suffix2941 := by decide +kernel

private theorem ok_root_4_7_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.l suffix2941 = some suffix2942 := by decide +kernel

private theorem ok_root_4_7_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.l T3_4.l.r T4_7.l.l T5_6.r.r suffix2942 = some suffix2943 := by decide +kernel

private theorem ok_root_4_7_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.l suffix2943 = some suffix2944 := by decide +kernel

private theorem ok_root_4_7_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.l T3_4.l.r T4_7.l.r T5_6.r.r suffix2944 = some suffix2945 := by decide +kernel

private theorem ok_root_4_7_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.l suffix2945 = some suffix2946 := by decide +kernel

private theorem ok_root_4_7_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.r T3_4.l.l T4_7.l.l T5_6.r.r suffix2946 = some suffix2947 := by decide +kernel

private theorem ok_root_4_7_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.l suffix2947 = some suffix2948 := by decide +kernel

private theorem ok_root_4_7_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.r T3_4.l.l T4_7.l.r T5_6.r.r suffix2948 = some suffix2949 := by decide +kernel

private theorem ok_root_4_7_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.l suffix2949 = some suffix2950 := by decide +kernel

private theorem ok_root_4_7_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.r T3_4.l.r T4_7.l.l T5_6.r.r suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_4_7_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.l suffix2951 = some suffix2974 := by decide +kernel

private theorem ok_root_4_7_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.l.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.l.r T3_4.l.r T4_7.l.r T5_6.r.r suffix2974 = some suffix3003 := by decide +kernel

private theorem ok_root_4_7_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_6.r suffix2681 = some suffix3003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.l T3_4.l T4_7.l T5_6.r suffix2682 = some suffix3003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2683)
            · exact ok_root_4_7_6_b1_b0
            · exact ok_root_4_7_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_4_7_6_b1_b2
            · exact ok_root_4_7_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_4_7_6_b1_b4
            · exact ok_root_4_7_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2721)
            · exact ok_root_4_7_6_b1_b6
            · exact ok_root_4_7_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
            · exact ok_root_4_7_6_b1_b8
            · exact ok_root_4_7_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
            · exact ok_root_4_7_6_b1_b10
            · exact ok_root_4_7_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_4_7_6_b1_b12
            · exact ok_root_4_7_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2905)
            · exact ok_root_4_7_6_b1_b14
            · exact ok_root_4_7_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
            · exact ok_root_4_7_6_b1_b16
            · exact ok_root_4_7_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2940)
            · exact ok_root_4_7_6_b1_b18
            · exact ok_root_4_7_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
            · exact ok_root_4_7_6_b1_b20
            · exact ok_root_4_7_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
            · exact ok_root_4_7_6_b1_b22
            · exact ok_root_4_7_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_4_7_6_b1_b24
            · exact ok_root_4_7_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_4_7_6_b1_b26
            · exact ok_root_4_7_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
            · exact ok_root_4_7_6_b1_b28
            · exact ok_root_4_7_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
            · exact ok_root_4_7_6_b1_b30
            · exact ok_root_4_7_6_b1_b31

private theorem ok_root_4_7_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.l T4_7.r T5_6.l suffix3003 = some suffix3040 := by decide +kernel

private theorem ok_root_4_7_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_9.l T3_4.l T4_7.r T5_6.r suffix3040 = some suffix3279 := by decide +kernel

private theorem ok_root_4_7_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.r T4_7.l T5_6.l suffix3279 = some suffix3300 := by decide +kernel

private theorem ok_root_4_7_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_9.l T3_4.r T4_7.l T5_6.r suffix3300 = some suffix3458 := by decide +kernel

private theorem ok_root_4_7_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_9.l T3_4.r T4_7.r T5_6.l suffix3458 = some suffix3467 := by decide +kernel

private theorem ok_root_4_7_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_9.l T3_4.r T4_7.r T5_6.r suffix3467 = some suffix3600 := by decide +kernel

private theorem ok_root_4_7_6_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.l suffix3601 = some suffix3602 := by decide +kernel

private theorem ok_root_4_7_6_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.r suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_4_7_6_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.l suffix3603 = some suffix3622 := by decide +kernel

private theorem ok_root_4_7_6_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.r suffix3622 = some suffix3655 := by decide +kernel

private theorem ok_root_4_7_6_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.l suffix3655 = some suffix3662 := by decide +kernel

private theorem ok_root_4_7_6_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.r suffix3662 = some suffix3693 := by decide +kernel

private theorem ok_root_4_7_6_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.l suffix3693 = some suffix3710 := by decide +kernel

private theorem ok_root_4_7_6_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.r suffix3710 = some suffix3743 := by decide +kernel

private theorem ok_root_4_7_6_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.l suffix3743 = some suffix3744 := by decide +kernel

private theorem ok_root_4_7_6_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.r suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_4_7_6_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.l suffix3745 = some suffix3746 := by decide +kernel

private theorem ok_root_4_7_6_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.r suffix3746 = some suffix3778 := by decide +kernel

private theorem ok_root_4_7_6_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.l suffix3778 = some suffix3779 := by decide +kernel

private theorem ok_root_4_7_6_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.r suffix3779 = some suffix3806 := by decide +kernel

private theorem ok_root_4_7_6_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.l suffix3806 = some suffix3827 := by decide +kernel

private theorem ok_root_4_7_6_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.r suffix3827 = some suffix3860 := by decide +kernel

private theorem ok_root_4_7_6_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.l suffix3860 = some suffix3860 := by decide +kernel

private theorem ok_root_4_7_6_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.l.r suffix3860 = some suffix3861 := by decide +kernel

private theorem ok_root_4_7_6_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.l suffix3861 = some suffix3862 := by decide +kernel

private theorem ok_root_4_7_6_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.l.r suffix3862 = some suffix3863 := by decide +kernel

private theorem ok_root_4_7_6_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.l suffix3863 = some suffix3863 := by decide +kernel

private theorem ok_root_4_7_6_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.l.r suffix3863 = some suffix3864 := by decide +kernel

private theorem ok_root_4_7_6_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.l suffix3864 = some suffix3865 := by decide +kernel

private theorem ok_root_4_7_6_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.l.r suffix3865 = some suffix3884 := by decide +kernel

private theorem ok_root_4_7_6_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.l suffix3884 = some suffix3884 := by decide +kernel

private theorem ok_root_4_7_6_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.l.r suffix3884 = some suffix3885 := by decide +kernel

private theorem ok_root_4_7_6_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.l suffix3885 = some suffix3886 := by decide +kernel

private theorem ok_root_4_7_6_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.l.r suffix3886 = some suffix3887 := by decide +kernel

private theorem ok_root_4_7_6_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.l suffix3887 = some suffix3887 := by decide +kernel

private theorem ok_root_4_7_6_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.l.r suffix3887 = some suffix3888 := by decide +kernel

private theorem ok_root_4_7_6_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.l suffix3888 = some suffix3889 := by decide +kernel

private theorem ok_root_4_7_6_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.l.r suffix3889 = some suffix3909 := by decide +kernel

private theorem ok_root_4_7_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.r T3_4.l T4_7.l T5_6.l suffix3600 = some suffix3909 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.l T4_7.l T5_6.l suffix3601 = some suffix3909
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3743)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_4_7_6_b8_b0
            · exact ok_root_4_7_6_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
            · exact ok_root_4_7_6_b8_b2
            · exact ok_root_4_7_6_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_4_7_6_b8_b4
            · exact ok_root_4_7_6_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3710)
            · exact ok_root_4_7_6_b8_b6
            · exact ok_root_4_7_6_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
            · exact ok_root_4_7_6_b8_b8
            · exact ok_root_4_7_6_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_4_7_6_b8_b10
            · exact ok_root_4_7_6_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_4_7_6_b8_b12
            · exact ok_root_4_7_6_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
            · exact ok_root_4_7_6_b8_b14
            · exact ok_root_4_7_6_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
            · exact ok_root_4_7_6_b8_b16
            · exact ok_root_4_7_6_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_4_7_6_b8_b18
            · exact ok_root_4_7_6_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_4_7_6_b8_b20
            · exact ok_root_4_7_6_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_4_7_6_b8_b22
            · exact ok_root_4_7_6_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
            · exact ok_root_4_7_6_b8_b24
            · exact ok_root_4_7_6_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3886)
            · exact ok_root_4_7_6_b8_b26
            · exact ok_root_4_7_6_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
            · exact ok_root_4_7_6_b8_b28
            · exact ok_root_4_7_6_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
            · exact ok_root_4_7_6_b8_b30
            · exact ok_root_4_7_6_b8_b31

private theorem ok_root_4_7_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.l suffix3910 = some suffix3911 := by decide +kernel

private theorem ok_root_4_7_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.r suffix3911 = some suffix3912 := by decide +kernel

private theorem ok_root_4_7_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.l suffix3912 = some suffix3945 := by decide +kernel

private theorem ok_root_4_7_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.r suffix3945 = some suffix3978 := by decide +kernel

private theorem ok_root_4_7_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.l suffix3978 = some suffix4011 := by decide +kernel

private theorem ok_root_4_7_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.r suffix4011 = some suffix4044 := by decide +kernel

private theorem ok_root_4_7_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.l suffix4044 = some suffix4077 := by decide +kernel

private theorem ok_root_4_7_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.r suffix4077 = some suffix4110 := by decide +kernel

private theorem ok_root_4_7_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.l suffix4110 = some suffix4111 := by decide +kernel

private theorem ok_root_4_7_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.r suffix4111 = some suffix4112 := by decide +kernel

private theorem ok_root_4_7_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.l suffix4112 = some suffix4145 := by decide +kernel

private theorem ok_root_4_7_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.r suffix4145 = some suffix4178 := by decide +kernel

private theorem ok_root_4_7_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.l suffix4178 = some suffix4211 := by decide +kernel

private theorem ok_root_4_7_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.r suffix4211 = some suffix4243 := by decide +kernel

private theorem ok_root_4_7_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.l suffix4243 = some suffix4276 := by decide +kernel

private theorem ok_root_4_7_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.r suffix4276 = some suffix4309 := by decide +kernel

private theorem ok_root_4_7_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.l suffix4309 = some suffix4310 := by decide +kernel

private theorem ok_root_4_7_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.l T5_6.r.r suffix4310 = some suffix4311 := by decide +kernel

private theorem ok_root_4_7_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.l suffix4311 = some suffix4341 := by decide +kernel

private theorem ok_root_4_7_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.l.r T5_6.r.r suffix4341 = some suffix4342 := by decide +kernel

private theorem ok_root_4_7_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.l suffix4342 = some suffix4343 := by decide +kernel

private theorem ok_root_4_7_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.l T5_6.r.r suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_4_7_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.l suffix4344 = some suffix4377 := by decide +kernel

private theorem ok_root_4_7_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.l.r T5_6.r.r suffix4377 = some suffix4410 := by decide +kernel

private theorem ok_root_4_7_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.l suffix4410 = some suffix4411 := by decide +kernel

private theorem ok_root_4_7_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.l T5_6.r.r suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_4_7_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.l suffix4412 = some suffix4440 := by decide +kernel

private theorem ok_root_4_7_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.l.r T5_6.r.r suffix4440 = some suffix4441 := by decide +kernel

private theorem ok_root_4_7_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.l suffix4441 = some suffix4442 := by decide +kernel

private theorem ok_root_4_7_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.l T5_6.r.r suffix4442 = some suffix4443 := by decide +kernel

private theorem ok_root_4_7_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.l suffix4443 = some suffix4476 := by decide +kernel

private theorem ok_root_4_7_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.l.r T5_6.r.r suffix4476 = some suffix4509 := by decide +kernel

private theorem ok_root_4_7_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_9.r T3_4.l T4_7.l T5_6.r suffix3909 = some suffix4509 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.l T4_7.l T5_6.r suffix3910 = some suffix4509
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3911)
            · exact ok_root_4_7_6_b9_b0
            · exact ok_root_4_7_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_4_7_6_b9_b2
            · exact ok_root_4_7_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_4_7_6_b9_b4
            · exact ok_root_4_7_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
            · exact ok_root_4_7_6_b9_b6
            · exact ok_root_4_7_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
            · exact ok_root_4_7_6_b9_b8
            · exact ok_root_4_7_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
            · exact ok_root_4_7_6_b9_b10
            · exact ok_root_4_7_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4211)
            · exact ok_root_4_7_6_b9_b12
            · exact ok_root_4_7_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_4_7_6_b9_b14
            · exact ok_root_4_7_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4310)
            · exact ok_root_4_7_6_b9_b16
            · exact ok_root_4_7_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_4_7_6_b9_b18
            · exact ok_root_4_7_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
            · exact ok_root_4_7_6_b9_b20
            · exact ok_root_4_7_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_4_7_6_b9_b22
            · exact ok_root_4_7_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
            · exact ok_root_4_7_6_b9_b24
            · exact ok_root_4_7_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4440)
            · exact ok_root_4_7_6_b9_b26
            · exact ok_root_4_7_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4442)
            · exact ok_root_4_7_6_b9_b28
            · exact ok_root_4_7_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
            · exact ok_root_4_7_6_b9_b30
            · exact ok_root_4_7_6_b9_b31

private theorem ok_root_4_7_6_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.l.l suffix4510 = some suffix4511 := by decide +kernel

private theorem ok_root_4_7_6_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.l.r suffix4511 = some suffix4543 := by decide +kernel

private theorem ok_root_4_7_6_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.l.l suffix4543 = some suffix4543 := by decide +kernel

private theorem ok_root_4_7_6_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.l.r suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_4_7_6_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.l.l suffix4544 = some suffix4553 := by decide +kernel

private theorem ok_root_4_7_6_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.l.r suffix4553 = some suffix4586 := by decide +kernel

private theorem ok_root_4_7_6_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.l.l suffix4586 = some suffix4586 := by decide +kernel

private theorem ok_root_4_7_6_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.l.r suffix4586 = some suffix4599 := by decide +kernel

private theorem ok_root_4_7_6_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.l.l suffix4599 = some suffix4600 := by decide +kernel

private theorem ok_root_4_7_6_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.l.r suffix4600 = some suffix4633 := by decide +kernel

private theorem ok_root_4_7_6_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.l.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_4_7_6_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.l.r suffix4634 = some suffix4635 := by decide +kernel

private theorem ok_root_4_7_6_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.l.l suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_4_7_6_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.l.r suffix4636 = some suffix4669 := by decide +kernel

private theorem ok_root_4_7_6_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.l.l suffix4669 = some suffix4670 := by decide +kernel

private theorem ok_root_4_7_6_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.l.r suffix4670 = some suffix4695 := by decide +kernel

private theorem ok_root_4_7_6_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.l.l suffix4695 = some suffix4696 := by decide +kernel

private theorem ok_root_4_7_6_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.l.r suffix4696 = some suffix4711 := by decide +kernel

private theorem ok_root_4_7_6_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.l.l suffix4711 = some suffix4711 := by decide +kernel

private theorem ok_root_4_7_6_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.l.r suffix4711 = some suffix4713 := by decide +kernel

private theorem ok_root_4_7_6_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.l.l suffix4713 = some suffix4714 := by decide +kernel

private theorem ok_root_4_7_6_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.l.r suffix4714 = some suffix4735 := by decide +kernel

private theorem ok_root_4_7_6_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.l.l suffix4735 = some suffix4735 := by decide +kernel

private theorem ok_root_4_7_6_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.l.r suffix4735 = some suffix4736 := by decide +kernel

private theorem ok_root_4_7_6_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.l.l suffix4736 = some suffix4737 := by decide +kernel

private theorem ok_root_4_7_6_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.l.r suffix4737 = some suffix4758 := by decide +kernel

private theorem ok_root_4_7_6_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.l.l suffix4758 = some suffix4758 := by decide +kernel

private theorem ok_root_4_7_6_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.l.r suffix4758 = some suffix4765 := by decide +kernel

private theorem ok_root_4_7_6_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.l.l suffix4765 = some suffix4766 := by decide +kernel

private theorem ok_root_4_7_6_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.l.r suffix4766 = some suffix4791 := by decide +kernel

private theorem ok_root_4_7_6_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.l.l suffix4791 = some suffix4792 := by decide +kernel

private theorem ok_root_4_7_6_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.l.r suffix4792 = some suffix4811 := by decide +kernel

private theorem ok_root_4_7_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_9.r T3_4.l T4_7.r T5_6.l suffix4509 = some suffix4811 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.l T4_7.r T5_6.l suffix4510 = some suffix4811
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4695)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
            · exact ok_root_4_7_6_b10_b0
            · exact ok_root_4_7_6_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
            · exact ok_root_4_7_6_b10_b2
            · exact ok_root_4_7_6_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4553)
            · exact ok_root_4_7_6_b10_b4
            · exact ok_root_4_7_6_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_4_7_6_b10_b6
            · exact ok_root_4_7_6_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4600)
            · exact ok_root_4_7_6_b10_b8
            · exact ok_root_4_7_6_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_4_7_6_b10_b10
            · exact ok_root_4_7_6_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
            · exact ok_root_4_7_6_b10_b12
            · exact ok_root_4_7_6_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4670)
            · exact ok_root_4_7_6_b10_b14
            · exact ok_root_4_7_6_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
            · exact ok_root_4_7_6_b10_b16
            · exact ok_root_4_7_6_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4711)
            · exact ok_root_4_7_6_b10_b18
            · exact ok_root_4_7_6_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
            · exact ok_root_4_7_6_b10_b20
            · exact ok_root_4_7_6_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4735)
            · exact ok_root_4_7_6_b10_b22
            · exact ok_root_4_7_6_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4737)
            · exact ok_root_4_7_6_b10_b24
            · exact ok_root_4_7_6_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
            · exact ok_root_4_7_6_b10_b26
            · exact ok_root_4_7_6_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_4_7_6_b10_b28
            · exact ok_root_4_7_6_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4792)
            · exact ok_root_4_7_6_b10_b30
            · exact ok_root_4_7_6_b10_b31

private theorem ok_root_4_7_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.l suffix4812 = some suffix4845 := by decide +kernel

private theorem ok_root_4_7_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.r suffix4845 = some suffix4878 := by decide +kernel

private theorem ok_root_4_7_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.l suffix4878 = some suffix4895 := by decide +kernel

private theorem ok_root_4_7_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.r suffix4895 = some suffix4916 := by decide +kernel

private theorem ok_root_4_7_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.l suffix4916 = some suffix4949 := by decide +kernel

private theorem ok_root_4_7_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.r suffix4949 = some suffix4982 := by decide +kernel

private theorem ok_root_4_7_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.l suffix4982 = some suffix5011 := by decide +kernel

private theorem ok_root_4_7_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.r suffix5011 = some suffix5044 := by decide +kernel

private theorem ok_root_4_7_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.l suffix5044 = some suffix5077 := by decide +kernel

private theorem ok_root_4_7_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.r suffix5077 = some suffix5110 := by decide +kernel

private theorem ok_root_4_7_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.l suffix5110 = some suffix5136 := by decide +kernel

private theorem ok_root_4_7_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.r suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_4_7_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.l suffix5137 = some suffix5170 := by decide +kernel

private theorem ok_root_4_7_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.r suffix5170 = some suffix5203 := by decide +kernel

private theorem ok_root_4_7_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.l suffix5203 = some suffix5236 := by decide +kernel

private theorem ok_root_4_7_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.r suffix5236 = some suffix5269 := by decide +kernel

private theorem ok_root_4_7_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.l suffix5269 = some suffix5299 := by decide +kernel

private theorem ok_root_4_7_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_6.r.r suffix5299 = some suffix5332 := by decide +kernel

private theorem ok_root_4_7_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.l suffix5332 = some suffix5340 := by decide +kernel

private theorem ok_root_4_7_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_6.r.r suffix5340 = some suffix5359 := by decide +kernel

private theorem ok_root_4_7_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.l suffix5359 = some suffix5392 := by decide +kernel

private theorem ok_root_4_7_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_6.r.r suffix5392 = some suffix5425 := by decide +kernel

private theorem ok_root_4_7_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.l suffix5425 = some suffix5451 := by decide +kernel

private theorem ok_root_4_7_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_6.r.r suffix5451 = some suffix5484 := by decide +kernel

private theorem ok_root_4_7_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.l suffix5484 = some suffix5517 := by decide +kernel

private theorem ok_root_4_7_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_6.r.r suffix5517 = some suffix5550 := by decide +kernel

private theorem ok_root_4_7_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.l suffix5550 = some suffix5577 := by decide +kernel

private theorem ok_root_4_7_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_6.r.r suffix5577 = some suffix5605 := by decide +kernel

private theorem ok_root_4_7_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.l suffix5605 = some suffix5638 := by decide +kernel

private theorem ok_root_4_7_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_6.r.r suffix5638 = some suffix5671 := by decide +kernel

private theorem ok_root_4_7_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.l suffix5671 = some suffix5704 := by decide +kernel

private theorem ok_root_4_7_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_6.r.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_4_7_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_9.r T3_4.l T4_7.r T5_6.r suffix4811 = some suffix5737 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.l T4_7.r T5_6.r suffix4812 = some suffix5737
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4845)
            · exact ok_root_4_7_6_b11_b0
            · exact ok_root_4_7_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_4_7_6_b11_b2
            · exact ok_root_4_7_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_4_7_6_b11_b4
            · exact ok_root_4_7_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
            · exact ok_root_4_7_6_b11_b6
            · exact ok_root_4_7_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_4_7_6_b11_b8
            · exact ok_root_4_7_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
            · exact ok_root_4_7_6_b11_b10
            · exact ok_root_4_7_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5170)
            · exact ok_root_4_7_6_b11_b12
            · exact ok_root_4_7_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5236)
            · exact ok_root_4_7_6_b11_b14
            · exact ok_root_4_7_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5299)
            · exact ok_root_4_7_6_b11_b16
            · exact ok_root_4_7_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5340)
            · exact ok_root_4_7_6_b11_b18
            · exact ok_root_4_7_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_4_7_6_b11_b20
            · exact ok_root_4_7_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
            · exact ok_root_4_7_6_b11_b22
            · exact ok_root_4_7_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
            · exact ok_root_4_7_6_b11_b24
            · exact ok_root_4_7_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
            · exact ok_root_4_7_6_b11_b26
            · exact ok_root_4_7_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
            · exact ok_root_4_7_6_b11_b28
            · exact ok_root_4_7_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_4_7_6_b11_b30
            · exact ok_root_4_7_6_b11_b31

private theorem ok_root_4_7_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.l T2_9.r T3_4.r T4_7.l T5_6.l suffix5737 = some suffix5867 := by decide +kernel

private theorem ok_root_4_7_6_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.l suffix5868 = some suffix5899 := by decide +kernel

private theorem ok_root_4_7_6_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.r suffix5899 = some suffix5932 := by decide +kernel

private theorem ok_root_4_7_6_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.l suffix5932 = some suffix5965 := by decide +kernel

private theorem ok_root_4_7_6_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.r suffix5965 = some suffix5998 := by decide +kernel

private theorem ok_root_4_7_6_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.l suffix5998 = some suffix5999 := by decide +kernel

private theorem ok_root_4_7_6_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.r suffix5999 = some suffix6000 := by decide +kernel

private theorem ok_root_4_7_6_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.l suffix6000 = some suffix6001 := by decide +kernel

private theorem ok_root_4_7_6_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.r suffix6001 = some suffix6002 := by decide +kernel

private theorem ok_root_4_7_6_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.l suffix6002 = some suffix6032 := by decide +kernel

private theorem ok_root_4_7_6_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.r suffix6032 = some suffix6063 := by decide +kernel

private theorem ok_root_4_7_6_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.l suffix6063 = some suffix6096 := by decide +kernel

private theorem ok_root_4_7_6_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.r suffix6096 = some suffix6129 := by decide +kernel

private theorem ok_root_4_7_6_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.l suffix6129 = some suffix6130 := by decide +kernel

private theorem ok_root_4_7_6_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.r suffix6130 = some suffix6131 := by decide +kernel

private theorem ok_root_4_7_6_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.l suffix6131 = some suffix6132 := by decide +kernel

private theorem ok_root_4_7_6_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.r suffix6132 = some suffix6133 := by decide +kernel

private theorem ok_root_4_7_6_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.l suffix6133 = some suffix6134 := by decide +kernel

private theorem ok_root_4_7_6_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.l.l T5_6.r.r suffix6134 = some suffix6135 := by decide +kernel

private theorem ok_root_4_7_6_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.l suffix6135 = some suffix6163 := by decide +kernel

private theorem ok_root_4_7_6_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.l.r T5_6.r.r suffix6163 = some suffix6196 := by decide +kernel

private theorem ok_root_4_7_6_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.l suffix6196 = some suffix6196 := by decide +kernel

private theorem ok_root_4_7_6_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.l.l T5_6.r.r suffix6196 = some suffix6197 := by decide +kernel

private theorem ok_root_4_7_6_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.l suffix6197 = some suffix6198 := by decide +kernel

private theorem ok_root_4_7_6_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.l.r T5_6.r.r suffix6198 = some suffix6199 := by decide +kernel

private theorem ok_root_4_7_6_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.l suffix6199 = some suffix6200 := by decide +kernel

private theorem ok_root_4_7_6_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.l.l T5_6.r.r suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_4_7_6_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.l suffix6201 = some suffix6232 := by decide +kernel

private theorem ok_root_4_7_6_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.l.r T5_6.r.r suffix6232 = some suffix6265 := by decide +kernel

private theorem ok_root_4_7_6_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.l suffix6265 = some suffix6265 := by decide +kernel

private theorem ok_root_4_7_6_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.l.l T5_6.r.r suffix6265 = some suffix6266 := by decide +kernel

private theorem ok_root_4_7_6_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.l suffix6266 = some suffix6267 := by decide +kernel

private theorem ok_root_4_7_6_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.l.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.l.r T5_6.r.r suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_4_7_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.l T2_9.r T3_4.r T4_7.l T5_6.r suffix5867 = some suffix6268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.r T4_7.l T5_6.r suffix5868 = some suffix6268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6133)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5998)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5899)
            · exact ok_root_4_7_6_b13_b0
            · exact ok_root_4_7_6_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5965)
            · exact ok_root_4_7_6_b13_b2
            · exact ok_root_4_7_6_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5999)
            · exact ok_root_4_7_6_b13_b4
            · exact ok_root_4_7_6_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6001)
            · exact ok_root_4_7_6_b13_b6
            · exact ok_root_4_7_6_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
            · exact ok_root_4_7_6_b13_b8
            · exact ok_root_4_7_6_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
            · exact ok_root_4_7_6_b13_b10
            · exact ok_root_4_7_6_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
            · exact ok_root_4_7_6_b13_b12
            · exact ok_root_4_7_6_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
            · exact ok_root_4_7_6_b13_b14
            · exact ok_root_4_7_6_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6134)
            · exact ok_root_4_7_6_b13_b16
            · exact ok_root_4_7_6_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6163)
            · exact ok_root_4_7_6_b13_b18
            · exact ok_root_4_7_6_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6196)
            · exact ok_root_4_7_6_b13_b20
            · exact ok_root_4_7_6_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
            · exact ok_root_4_7_6_b13_b22
            · exact ok_root_4_7_6_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
            · exact ok_root_4_7_6_b13_b24
            · exact ok_root_4_7_6_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
            · exact ok_root_4_7_6_b13_b26
            · exact ok_root_4_7_6_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
            · exact ok_root_4_7_6_b13_b28
            · exact ok_root_4_7_6_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_4_7_6_b13_b30
            · exact ok_root_4_7_6_b13_b31

private theorem ok_root_4_7_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.l T2_9.r T3_4.r T4_7.r T5_6.l suffix6268 = some suffix6397 := by decide +kernel

private theorem ok_root_4_7_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.l T5_6.r.l suffix6398 = some suffix6431 := by decide +kernel

private theorem ok_root_4_7_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.l T5_6.r.r suffix6431 = some suffix6464 := by decide +kernel

private theorem ok_root_4_7_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.r T5_6.r.l suffix6464 = some suffix6490 := by decide +kernel

private theorem ok_root_4_7_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.r T5_6.r.r suffix6490 = some suffix6523 := by decide +kernel

private theorem ok_root_4_7_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.l T5_6.r.l suffix6523 = some suffix6524 := by decide +kernel

private theorem ok_root_4_7_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.l T5_6.r.r suffix6524 = some suffix6525 := by decide +kernel

private theorem ok_root_4_7_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.r T5_6.r.l suffix6525 = some suffix6526 := by decide +kernel

private theorem ok_root_4_7_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.r T5_6.r.r suffix6526 = some suffix6527 := by decide +kernel

private theorem ok_root_4_7_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.l T5_6.r.l suffix6527 = some suffix6560 := by decide +kernel

private theorem ok_root_4_7_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.l T5_6.r.r suffix6560 = some suffix6593 := by decide +kernel

private theorem ok_root_4_7_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.r T5_6.r.l suffix6593 = some suffix6626 := by decide +kernel

private theorem ok_root_4_7_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.r T5_6.r.r suffix6626 = some suffix6659 := by decide +kernel

private theorem ok_root_4_7_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.l T5_6.r.l suffix6659 = some suffix6660 := by decide +kernel

private theorem ok_root_4_7_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.l T5_6.r.r suffix6660 = some suffix6661 := by decide +kernel

private theorem ok_root_4_7_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.r T5_6.r.l suffix6661 = some suffix6662 := by decide +kernel

private theorem ok_root_4_7_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.r T5_6.r.r suffix6662 = some suffix6663 := by decide +kernel

private theorem ok_root_4_7_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.l T5_6.r.l suffix6663 = some suffix6693 := by decide +kernel

private theorem ok_root_4_7_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.l T5_6.r.r suffix6693 = some suffix6726 := by decide +kernel

private theorem ok_root_4_7_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.r T5_6.r.l suffix6726 = some suffix6743 := by decide +kernel

private theorem ok_root_4_7_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.r T5_6.r.r suffix6743 = some suffix6775 := by decide +kernel

private theorem ok_root_4_7_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.l T5_6.r.l suffix6775 = some suffix6776 := by decide +kernel

private theorem ok_root_4_7_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.l T5_6.r.r suffix6776 = some suffix6777 := by decide +kernel

private theorem ok_root_4_7_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.r T5_6.r.l suffix6777 = some suffix6778 := by decide +kernel

private theorem ok_root_4_7_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.r T5_6.r.r suffix6778 = some suffix6779 := by decide +kernel

private theorem ok_root_4_7_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.l T5_6.r.l suffix6779 = some suffix6812 := by decide +kernel

private theorem ok_root_4_7_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.l T5_6.r.r suffix6812 = some suffix6845 := by decide +kernel

private theorem ok_root_4_7_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.r T5_6.r.l suffix6845 = some suffix6875 := by decide +kernel

private theorem ok_root_4_7_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.r T5_6.r.r suffix6875 = some suffix6908 := by decide +kernel

private theorem ok_root_4_7_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.l T5_6.r.l suffix6908 = some suffix6909 := by decide +kernel

private theorem ok_root_4_7_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.l T5_6.r.r suffix6909 = some suffix6910 := by decide +kernel

private theorem ok_root_4_7_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.r T5_6.r.l suffix6910 = some suffix6911 := by decide +kernel

private theorem ok_root_4_7_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_6.r.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.r T5_6.r.r suffix6911 = some suffix6912 := by decide +kernel

private theorem ok_root_4_7_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.l T2_9.r T3_4.r T4_7.r T5_6.r suffix6397 = some suffix6912 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.r T4_7.r T5_6.r suffix6398 = some suffix6912
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6527)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
            · exact ok_root_4_7_6_b15_b0
            · exact ok_root_4_7_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
            · exact ok_root_4_7_6_b15_b2
            · exact ok_root_4_7_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
            · exact ok_root_4_7_6_b15_b4
            · exact ok_root_4_7_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
            · exact ok_root_4_7_6_b15_b6
            · exact ok_root_4_7_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
            · exact ok_root_4_7_6_b15_b8
            · exact ok_root_4_7_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
            · exact ok_root_4_7_6_b15_b10
            · exact ok_root_4_7_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6660)
            · exact ok_root_4_7_6_b15_b12
            · exact ok_root_4_7_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
            · exact ok_root_4_7_6_b15_b14
            · exact ok_root_4_7_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6693)
            · exact ok_root_4_7_6_b15_b16
            · exact ok_root_4_7_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
            · exact ok_root_4_7_6_b15_b18
            · exact ok_root_4_7_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
            · exact ok_root_4_7_6_b15_b20
            · exact ok_root_4_7_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_4_7_6_b15_b22
            · exact ok_root_4_7_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6812)
            · exact ok_root_4_7_6_b15_b24
            · exact ok_root_4_7_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_4_7_6_b15_b26
            · exact ok_root_4_7_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_4_7_6_b15_b28
            · exact ok_root_4_7_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6911)
            · exact ok_root_4_7_6_b15_b30
            · exact ok_root_4_7_6_b15_b31

private theorem ok_root_4_7_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_9.l T3_4.l T4_7.l T5_6.l suffix6912 = some suffix6913 := by decide +kernel

private theorem ok_root_4_7_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_9.l T3_4.l T4_7.l T5_6.r suffix6913 = some suffix6918 := by decide +kernel

private theorem ok_root_4_7_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_9.l T3_4.l T4_7.r T5_6.l suffix6918 = some suffix6919 := by decide +kernel

private theorem ok_root_4_7_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_9.l T3_4.l T4_7.r T5_6.r suffix6919 = some suffix6925 := by decide +kernel

private theorem ok_root_4_7_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_9.l T3_4.r T4_7.l T5_6.l suffix6925 = some suffix6925 := by decide +kernel

private theorem ok_root_4_7_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_9.l T3_4.r T4_7.l T5_6.r suffix6925 = some suffix6926 := by decide +kernel

private theorem ok_root_4_7_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_9.l T3_4.r T4_7.r T5_6.l suffix6926 = some suffix6926 := by decide +kernel

private theorem ok_root_4_7_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_9.l T3_4.r T4_7.r T5_6.r suffix6926 = some suffix6929 := by decide +kernel

private theorem ok_root_4_7_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_9.r T3_4.l T4_7.l T5_6.l suffix6929 = some suffix6930 := by decide +kernel

private theorem ok_root_4_7_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_9.r T3_4.l T4_7.l T5_6.r suffix6930 = some suffix6939 := by decide +kernel

private theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_9.r T3_4.l T4_7.r T5_6.l suffix6939 = some suffix6946 := by decide +kernel

private theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_9.r T3_4.l T4_7.r T5_6.r suffix6946 = some suffix7179 := by decide +kernel

private theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_9.r T3_4.r T4_7.l T5_6.l suffix7179 = some suffix7180 := by decide +kernel

private theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_9.r T3_4.r T4_7.l T5_6.r suffix7180 = some suffix7187 := by decide +kernel

private theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_9.r T3_4.r T4_7.r T5_6.l suffix7187 = some suffix7190 := by decide +kernel

private theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_9.r T3_4.r T4_7.r T5_6.r suffix7190 = some suffix7327 := by decide +kernel

private theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_9 T2_9 T3_4 T4_7 T5_6 suffix2564 = some suffix7327 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_9 T3_4 T4_7 T5_6 suffix2565 = some suffix7327
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6912)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3600)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3040)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3467)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6929)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6930)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6946)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

private theorem ok_root_4_7_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_7.l suffix7328 = some suffix7374 := by decide +kernel

private theorem ok_root_4_7_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_9.l T3_4.l T4_7.l T5_7.r suffix7374 = some suffix7375 := by decide +kernel

private theorem ok_root_4_7_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_9.l T3_4.l T4_7.r T5_7.l suffix7375 = some suffix7461 := by decide +kernel

private theorem ok_root_4_7_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_9.l T3_4.l T4_7.r T5_7.r suffix7461 = some suffix7462 := by decide +kernel

private theorem ok_root_4_7_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_9.l T3_4.r T4_7.l T5_7.l suffix7462 = some suffix7511 := by decide +kernel

private theorem ok_root_4_7_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_9.l T3_4.r T4_7.l T5_7.r suffix7511 = some suffix7512 := by decide +kernel

private theorem ok_root_4_7_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_9.l T3_4.r T4_7.r T5_7.l suffix7512 = some suffix7593 := by decide +kernel

private theorem ok_root_4_7_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_9.l T3_4.r T4_7.r T5_7.r suffix7593 = some suffix7594 := by decide +kernel

private theorem ok_root_4_7_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_9.r T3_4.l T4_7.l T5_7.l suffix7594 = some suffix7834 := by decide +kernel

private theorem ok_root_4_7_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_9.r T3_4.l T4_7.l T5_7.r suffix7834 = some suffix7835 := by decide +kernel

private theorem ok_root_4_7_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_7.l.l suffix7836 = some suffix7861 := by decide +kernel

private theorem ok_root_4_7_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.l T5_7.l.r suffix7861 = some suffix7862 := by decide +kernel

private theorem ok_root_4_7_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_7.l.l suffix7862 = some suffix7863 := by decide +kernel

private theorem ok_root_4_7_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.l T4_7.r.r T5_7.l.r suffix7863 = some suffix7864 := by decide +kernel

private theorem ok_root_4_7_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_7.l.l suffix7864 = some suffix7897 := by decide +kernel

private theorem ok_root_4_7_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.l T5_7.l.r suffix7897 = some suffix7898 := by decide +kernel

private theorem ok_root_4_7_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_7.l.l suffix7898 = some suffix7929 := by decide +kernel

private theorem ok_root_4_7_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.l.r T4_7.r.r T5_7.l.r suffix7929 = some suffix7930 := by decide +kernel

private theorem ok_root_4_7_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_7.l.l suffix7930 = some suffix7952 := by decide +kernel

private theorem ok_root_4_7_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.l T5_7.l.r suffix7952 = some suffix7953 := by decide +kernel

private theorem ok_root_4_7_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_7.l.l suffix7953 = some suffix7954 := by decide +kernel

private theorem ok_root_4_7_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.l T4_7.r.r T5_7.l.r suffix7954 = some suffix7954 := by decide +kernel

private theorem ok_root_4_7_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_7.l.l suffix7954 = some suffix7987 := by decide +kernel

private theorem ok_root_4_7_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.l T5_7.l.r suffix7987 = some suffix8005 := by decide +kernel

private theorem ok_root_4_7_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_7.l.l suffix8005 = some suffix8030 := by decide +kernel

private theorem ok_root_4_7_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.l.r T4_7.r.r T5_7.l.r suffix8030 = some suffix8031 := by decide +kernel

private theorem ok_root_4_7_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_7.l.l suffix8031 = some suffix8054 := by decide +kernel

private theorem ok_root_4_7_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.l T5_7.l.r suffix8054 = some suffix8055 := by decide +kernel

private theorem ok_root_4_7_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_7.l.l suffix8055 = some suffix8066 := by decide +kernel

private theorem ok_root_4_7_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.l T4_7.r.r T5_7.l.r suffix8066 = some suffix8067 := by decide +kernel

private theorem ok_root_4_7_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_7.l.l suffix8067 = some suffix8100 := by decide +kernel

private theorem ok_root_4_7_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.l T5_7.l.r suffix8100 = some suffix8101 := by decide +kernel

private theorem ok_root_4_7_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_7.l.l suffix8101 = some suffix8134 := by decide +kernel

private theorem ok_root_4_7_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.l.r T4_7.r.r T5_7.l.r suffix8134 = some suffix8135 := by decide +kernel

private theorem ok_root_4_7_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_7.l.l suffix8135 = some suffix8159 := by decide +kernel

private theorem ok_root_4_7_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.l T5_7.l.r suffix8159 = some suffix8160 := by decide +kernel

private theorem ok_root_4_7_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_7.l.l suffix8160 = some suffix8179 := by decide +kernel

private theorem ok_root_4_7_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.l T4_7.r.r T5_7.l.r suffix8179 = some suffix8180 := by decide +kernel

private theorem ok_root_4_7_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_7.l.l suffix8180 = some suffix8213 := by decide +kernel

private theorem ok_root_4_7_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.l T5_7.l.r suffix8213 = some suffix8236 := by decide +kernel

private theorem ok_root_4_7_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_7.l.l suffix8236 = some suffix8269 := by decide +kernel

private theorem ok_root_4_7_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.l.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.l.r T4_7.r.r T5_7.l.r suffix8269 = some suffix8270 := by decide +kernel

private theorem ok_root_4_7_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_9.r T3_4.l T4_7.r T5_7.l suffix7835 = some suffix8270 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.l T4_7.r T5_7.l suffix7836 = some suffix8270
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
            · exact ok_root_4_7_7_b10_b0
            · exact ok_root_4_7_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7863)
            · exact ok_root_4_7_7_b10_b2
            · exact ok_root_4_7_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7897)
            · exact ok_root_4_7_7_b10_b4
            · exact ok_root_4_7_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_4_7_7_b10_b6
            · exact ok_root_4_7_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_4_7_7_b10_b8
            · exact ok_root_4_7_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7954)
            · exact ok_root_4_7_7_b10_b10
            · exact ok_root_4_7_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7987)
            · exact ok_root_4_7_7_b10_b12
            · exact ok_root_4_7_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
            · exact ok_root_4_7_7_b10_b14
            · exact ok_root_4_7_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
            · exact ok_root_4_7_7_b10_b16
            · exact ok_root_4_7_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_4_7_7_b10_b18
            · exact ok_root_4_7_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_4_7_7_b10_b20
            · exact ok_root_4_7_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_4_7_7_b10_b22
            · exact ok_root_4_7_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8159)
            · exact ok_root_4_7_7_b10_b24
            · exact ok_root_4_7_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_4_7_7_b10_b26
            · exact ok_root_4_7_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8213)
            · exact ok_root_4_7_7_b10_b28
            · exact ok_root_4_7_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
            · exact ok_root_4_7_7_b10_b30
            · exact ok_root_4_7_7_b10_b31

private theorem ok_root_4_7_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_9.r T3_4.l T4_7.r T5_7.r suffix8270 = some suffix8271 := by decide +kernel

private theorem ok_root_4_7_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_9.r T3_4.r T4_7.l T5_7.l suffix8271 = some suffix8446 := by decide +kernel

private theorem ok_root_4_7_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_9.r T3_4.r T4_7.l T5_7.r suffix8446 = some suffix8447 := by decide +kernel

private theorem ok_root_4_7_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.l T5_7.l.l suffix8448 = some suffix8481 := by decide +kernel

private theorem ok_root_4_7_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.l T5_7.l.r suffix8481 = some suffix8514 := by decide +kernel

private theorem ok_root_4_7_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.r T5_7.l.l suffix8514 = some suffix8547 := by decide +kernel

private theorem ok_root_4_7_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.r.l T4_7.r.r T5_7.l.r suffix8547 = some suffix8548 := by decide +kernel

private theorem ok_root_4_7_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.l T5_7.l.l suffix8548 = some suffix8549 := by decide +kernel

private theorem ok_root_4_7_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.l T5_7.l.r suffix8549 = some suffix8550 := by decide +kernel

private theorem ok_root_4_7_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.r T5_7.l.l suffix8550 = some suffix8551 := by decide +kernel

private theorem ok_root_4_7_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.l T3_4.r.r T4_7.r.r T5_7.l.r suffix8551 = some suffix8552 := by decide +kernel

private theorem ok_root_4_7_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.l T5_7.l.l suffix8552 = some suffix8585 := by decide +kernel

private theorem ok_root_4_7_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.l T5_7.l.r suffix8585 = some suffix8617 := by decide +kernel

private theorem ok_root_4_7_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.r T5_7.l.l suffix8617 = some suffix8650 := by decide +kernel

private theorem ok_root_4_7_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.r.l T4_7.r.r T5_7.l.r suffix8650 = some suffix8651 := by decide +kernel

private theorem ok_root_4_7_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.l T5_7.l.l suffix8651 = some suffix8652 := by decide +kernel

private theorem ok_root_4_7_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.l T5_7.l.r suffix8652 = some suffix8653 := by decide +kernel

private theorem ok_root_4_7_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.r T5_7.l.l suffix8653 = some suffix8654 := by decide +kernel

private theorem ok_root_4_7_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_9.r.r T3_4.r.r T4_7.r.r T5_7.l.r suffix8654 = some suffix8655 := by decide +kernel

private theorem ok_root_4_7_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.l T5_7.l.l suffix8655 = some suffix8688 := by decide +kernel

private theorem ok_root_4_7_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.l T5_7.l.r suffix8688 = some suffix8689 := by decide +kernel

private theorem ok_root_4_7_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.r T5_7.l.l suffix8689 = some suffix8722 := by decide +kernel

private theorem ok_root_4_7_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.r.l T4_7.r.r T5_7.l.r suffix8722 = some suffix8755 := by decide +kernel

private theorem ok_root_4_7_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.l T5_7.l.l suffix8755 = some suffix8756 := by decide +kernel

private theorem ok_root_4_7_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.l T5_7.l.r suffix8756 = some suffix8757 := by decide +kernel

private theorem ok_root_4_7_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.r T5_7.l.l suffix8757 = some suffix8758 := by decide +kernel

private theorem ok_root_4_7_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.l T3_4.r.r T4_7.r.r T5_7.l.r suffix8758 = some suffix8759 := by decide +kernel

private theorem ok_root_4_7_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.l T5_7.l.l suffix8759 = some suffix8792 := by decide +kernel

private theorem ok_root_4_7_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.l T5_7.l.r suffix8792 = some suffix8825 := by decide +kernel

private theorem ok_root_4_7_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.r T5_7.l.l suffix8825 = some suffix8858 := by decide +kernel

private theorem ok_root_4_7_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.r.l T4_7.r.r T5_7.l.r suffix8858 = some suffix8859 := by decide +kernel

private theorem ok_root_4_7_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.l T5_7.l.l suffix8859 = some suffix8860 := by decide +kernel

private theorem ok_root_4_7_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.l T5_7.l.r suffix8860 = some suffix8861 := by decide +kernel

private theorem ok_root_4_7_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.r T5_7.l.l suffix8861 = some suffix8862 := by decide +kernel

private theorem ok_root_4_7_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_9.r.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_9.r.r T3_4.r.r T4_7.r.r T5_7.l.r suffix8862 = some suffix8863 := by decide +kernel

private theorem ok_root_4_7_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_9.r T3_4.r T4_7.r T5_7.l suffix8447 = some suffix8863 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_9.r T3_4.r T4_7.r T5_7.l suffix8448 = some suffix8863
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8481)
            · exact ok_root_4_7_7_b14_b0
            · exact ok_root_4_7_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
            · exact ok_root_4_7_7_b14_b2
            · exact ok_root_4_7_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8549)
            · exact ok_root_4_7_7_b14_b4
            · exact ok_root_4_7_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
            · exact ok_root_4_7_7_b14_b6
            · exact ok_root_4_7_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
            · exact ok_root_4_7_7_b14_b8
            · exact ok_root_4_7_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8650)
            · exact ok_root_4_7_7_b14_b10
            · exact ok_root_4_7_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_4_7_7_b14_b12
            · exact ok_root_4_7_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
            · exact ok_root_4_7_7_b14_b14
            · exact ok_root_4_7_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_4_7_7_b14_b16
            · exact ok_root_4_7_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8722)
            · exact ok_root_4_7_7_b14_b18
            · exact ok_root_4_7_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8756)
            · exact ok_root_4_7_7_b14_b20
            · exact ok_root_4_7_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
            · exact ok_root_4_7_7_b14_b22
            · exact ok_root_4_7_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8792)
            · exact ok_root_4_7_7_b14_b24
            · exact ok_root_4_7_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8858)
            · exact ok_root_4_7_7_b14_b26
            · exact ok_root_4_7_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8860)
            · exact ok_root_4_7_7_b14_b28
            · exact ok_root_4_7_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
            · exact ok_root_4_7_7_b14_b30
            · exact ok_root_4_7_7_b14_b31

private theorem ok_root_4_7_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_9.r T3_4.r T4_7.r T5_7.r suffix8863 = some suffix8880 := by decide +kernel

private theorem ok_root_4_7_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_9.l T3_4.l T4_7.l T5_7.l suffix8880 = some suffix8881 := by decide +kernel

private theorem ok_root_4_7_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_9.l T3_4.l T4_7.l T5_7.r suffix8881 = some suffix8881 := by decide +kernel

private theorem ok_root_4_7_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_9.l T3_4.l T4_7.r T5_7.l suffix8881 = some suffix8887 := by decide +kernel

private theorem ok_root_4_7_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_9.l T3_4.l T4_7.r T5_7.r suffix8887 = some suffix8888 := by decide +kernel

private theorem ok_root_4_7_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_9.l T3_4.r T4_7.l T5_7.l suffix8888 = some suffix8889 := by decide +kernel

private theorem ok_root_4_7_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_9.l T3_4.r T4_7.l T5_7.r suffix8889 = some suffix8889 := by decide +kernel

private theorem ok_root_4_7_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_9.l T3_4.r T4_7.r T5_7.l suffix8889 = some suffix8898 := by decide +kernel

private theorem ok_root_4_7_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_9.l T3_4.r T4_7.r T5_7.r suffix8898 = some suffix8899 := by decide +kernel

private theorem ok_root_4_7_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_9.r T3_4.l T4_7.l T5_7.l suffix8899 = some suffix8906 := by decide +kernel

private theorem ok_root_4_7_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_9.r T3_4.l T4_7.l T5_7.r suffix8906 = some suffix8906 := by decide +kernel

private theorem ok_root_4_7_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_9.r T3_4.l T4_7.r T5_7.l suffix8906 = some suffix9041 := by decide +kernel

private theorem ok_root_4_7_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_9.r T3_4.l T4_7.r T5_7.r suffix9041 = some suffix9042 := by decide +kernel

private theorem ok_root_4_7_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_9.r T3_4.r T4_7.l T5_7.l suffix9042 = some suffix9043 := by decide +kernel

private theorem ok_root_4_7_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_9.r T3_4.r T4_7.l T5_7.r suffix9043 = some suffix9044 := by decide +kernel

private theorem ok_root_4_7_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_9.r T3_4.r T4_7.r T5_7.l suffix9044 = some suffix9165 := by decide +kernel

private theorem ok_root_4_7_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_9.r T3_4.r T4_7.r T5_7.r suffix9165 = some suffix9166 := by decide +kernel

private theorem ok_root_4_7_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add T4_7.v).add T5_7.v) T1_9 T2_9 T3_4 T4_7 T5_7 suffix7327 = some suffix9166 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_9 T3_4 T4_7 T5_7 suffix7328 = some suffix9166
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
            · exact ok_root_4_7_7_b0
            · exact ok_root_4_7_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
            · exact ok_root_4_7_7_b2
            · exact ok_root_4_7_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_4_7_7_b4
            · exact ok_root_4_7_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7593)
            · exact ok_root_4_7_7_b6
            · exact ok_root_4_7_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
            · exact ok_root_4_7_7_b8
            · exact ok_root_4_7_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8270)
            · exact ok_root_4_7_7_b10
            · exact ok_root_4_7_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8446)
            · exact ok_root_4_7_7_b12
            · exact ok_root_4_7_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
            · exact ok_root_4_7_7_b14
            · exact ok_root_4_7_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8881)
            · exact ok_root_4_7_7_b16
            · exact ok_root_4_7_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
            · exact ok_root_4_7_7_b18
            · exact ok_root_4_7_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8889)
            · exact ok_root_4_7_7_b20
            · exact ok_root_4_7_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8898)
            · exact ok_root_4_7_7_b22
            · exact ok_root_4_7_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_4_7_7_b24
            · exact ok_root_4_7_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9041)
            · exact ok_root_4_7_7_b26
            · exact ok_root_4_7_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9043)
            · exact ok_root_4_7_7_b28
            · exact ok_root_4_7_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9165)
            · exact ok_root_4_7_7_b30
            · exact ok_root_4_7_7_b31

private theorem ok_root_4_7_8 : run_root_4_7 T5_8 suffix9166 = some suffix9169 := by decide +kernel

private theorem ok_root_4_7_9 : run_root_4_7 T5_9 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_7_10 : run_root_4_7 T5_10 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_7_11 : run_root_4_7 T5_11 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2555 = some suffix9169 := by
  have h12 : allH [] run_root_4_7 suffix9169 = some suffix9169 := rfl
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

private noncomputable def run_root_4_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_4.v).add T4_8.v).add v.v) T1_9 T2_9 T3_4 T4_8 v

private theorem ok_root_4_8_0 : run_root_4_8 T5_0 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_8_1 : run_root_4_8 T5_1 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_8_2 : run_root_4_8 T5_2 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_8_3 : run_root_4_8 T5_3 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_8_4 : run_root_4_8 T5_4 suffix9169 = some suffix9169 := by decide +kernel

private theorem ok_root_4_8_5 : run_root_4_8 T5_5 suffix9169 = some suffix9170 := by decide +kernel

private theorem ok_root_4_8_6 : run_root_4_8 T5_6 suffix9170 = some suffix9273 := by decide +kernel

private theorem ok_root_4_8_7 : run_root_4_8 T5_7 suffix9273 = some suffix9435 := by decide +kernel

private theorem ok_root_4_8_8 : run_root_4_8 T5_8 suffix9435 = some suffix9439 := by decide +kernel

private theorem ok_root_4_8_9 : run_root_4_8 T5_9 suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_4_8_10 : run_root_4_8 T5_10 suffix9440 = some suffix9440 := by decide +kernel

private theorem ok_root_4_8_11 : run_root_4_8 T5_11 suffix9440 = some suffix9440 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix9169 = some suffix9440 := by
  have h12 : allH [] run_root_4_8 suffix9440 = some suffix9440 := rfl
  have h11 := prepend (f := run_root_4_8) ok_root_4_8_11 h12
  have h10 := prepend (f := run_root_4_8) ok_root_4_8_10 h11
  have h9 := prepend (f := run_root_4_8) ok_root_4_8_9 h10
  have h8 := prepend (f := run_root_4_8) ok_root_4_8_8 h9
  have h7 := prepend (f := run_root_4_8) ok_root_4_8_7 h8
  have h6 := prepend (f := run_root_4_8) ok_root_4_8_6 h7
  have h5 := prepend (f := run_root_4_8) ok_root_4_8_5 h6
  have h4 := prepend (f := run_root_4_8) ok_root_4_8_4 h5
  have h3 := prepend (f := run_root_4_8) ok_root_4_8_3 h4
  have h2 := prepend (f := run_root_4_8) ok_root_4_8_2 h3
  have h1 := prepend (f := run_root_4_8) ok_root_4_8_1 h2
  have h0 := prepend (f := run_root_4_8) ok_root_4_8_0 h1
  exact h0

private theorem ok_root_4_9 : run_root_4 T4_9 suffix9440 = some suffix9445 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix9445 = some suffix9447 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix9447 = some suffix9447 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix2495 = some suffix9447 := by
  have h12 : allH [] run_root_4 suffix9447 = some suffix9447 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix9447 = some suffix9493 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9493 = some suffix9495 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9495 = some suffix9496 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9496 = some suffix9506 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9506 = some suffix9635 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix9635 = some suffix9738 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9738 = some suffix9756 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_9.v) T1_9 T2_9 L3 L4 L5 suffix0 = some suffix9756 := by
  have h12 : allH [] run_root suffix9756 = some suffix9756 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_9 L3 L4 L5 hs_9_9 = true := by
  rw [Replay09_09.original]
  exact Replay09_09.checked
#print axioms sub2_9_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
