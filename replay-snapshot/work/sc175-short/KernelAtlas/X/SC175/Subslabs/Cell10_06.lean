import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_6.v).add v.v) T1_10 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix93 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix93 = some suffix212 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix212 = some suffix222 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix222 = some suffix223 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix223 = some suffix225 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix225 = some suffix271 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add v.v) T1_10 T2_6 T3_7 v L5

private noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_0.v).add v.v) T1_10 T2_6 T3_7 T4_0 v

private theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix271 = some suffix271 := by decide +kernel

private theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix271 = some suffix274 := by decide +kernel

private theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.l suffix275 = some suffix286 := by decide +kernel

private theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_8.r suffix286 = some suffix407 := by decide +kernel

private theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.l suffix407 = some suffix408 := by decide +kernel

private theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_8.r suffix408 = some suffix409 := by decide +kernel

private theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.l suffix409 = some suffix410 := by decide +kernel

private theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_8.r suffix410 = some suffix545 := by decide +kernel

private theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.l suffix545 = some suffix545 := by decide +kernel

private theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_8.r suffix545 = some suffix552 := by decide +kernel

private theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.l suffix552 = some suffix553 := by decide +kernel

private theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_8.r suffix553 = some suffix562 := by decide +kernel

private theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.l suffix562 = some suffix562 := by decide +kernel

private theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_8.r suffix562 = some suffix563 := by decide +kernel

private theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.l suffix563 = some suffix564 := by decide +kernel

private theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_8.r suffix564 = some suffix570 := by decide +kernel

private theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.l suffix570 = some suffix570 := by decide +kernel

private theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_8.r suffix570 = some suffix571 := by decide +kernel

private theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.l suffix571 = some suffix588 := by decide +kernel

private theorem ok_root_7_0_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l suffix589 = some suffix590 := by decide +kernel

private theorem ok_root_7_0_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r suffix590 = some suffix591 := by decide +kernel

private theorem ok_root_7_0_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_7_0_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r suffix592 = some suffix593 := by decide +kernel

private theorem ok_root_7_0_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l suffix593 = some suffix626 := by decide +kernel

private theorem ok_root_7_0_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r suffix626 = some suffix659 := by decide +kernel

private theorem ok_root_7_0_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l suffix659 = some suffix692 := by decide +kernel

private theorem ok_root_7_0_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r suffix692 = some suffix725 := by decide +kernel

private theorem ok_root_7_0_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l suffix725 = some suffix726 := by decide +kernel

private theorem ok_root_7_0_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r suffix726 = some suffix727 := by decide +kernel

private theorem ok_root_7_0_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l suffix727 = some suffix728 := by decide +kernel

private theorem ok_root_7_0_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r suffix728 = some suffix729 := by decide +kernel

private theorem ok_root_7_0_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l suffix729 = some suffix762 := by decide +kernel

private theorem ok_root_7_0_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r suffix762 = some suffix795 := by decide +kernel

private theorem ok_root_7_0_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l suffix795 = some suffix827 := by decide +kernel

private theorem ok_root_7_0_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r suffix827 = some suffix860 := by decide +kernel

private theorem ok_root_7_0_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.l suffix860 = some suffix861 := by decide +kernel

private theorem ok_root_7_0_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_8.r.r suffix861 = some suffix862 := by decide +kernel

private theorem ok_root_7_0_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.l suffix862 = some suffix863 := by decide +kernel

private theorem ok_root_7_0_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_8.r.r suffix863 = some suffix864 := by decide +kernel

private theorem ok_root_7_0_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.l suffix864 = some suffix890 := by decide +kernel

private theorem ok_root_7_0_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_8.r.r suffix890 = some suffix923 := by decide +kernel

private theorem ok_root_7_0_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.l suffix923 = some suffix955 := by decide +kernel

private theorem ok_root_7_0_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_8.r.r suffix955 = some suffix988 := by decide +kernel

private theorem ok_root_7_0_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.l suffix988 = some suffix989 := by decide +kernel

private theorem ok_root_7_0_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_8.r.r suffix989 = some suffix990 := by decide +kernel

private theorem ok_root_7_0_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.l suffix990 = some suffix991 := by decide +kernel

private theorem ok_root_7_0_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_8.r.r suffix991 = some suffix992 := by decide +kernel

private theorem ok_root_7_0_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.l suffix992 = some suffix1016 := by decide +kernel

private theorem ok_root_7_0_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_8.r.r suffix1016 = some suffix1049 := by decide +kernel

private theorem ok_root_7_0_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.l suffix1049 = some suffix1082 := by decide +kernel

private theorem ok_root_7_0_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_8.r.r suffix1082 = some suffix1115 := by decide +kernel

private theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.r suffix588 = some suffix1115 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.l T4_0.l T5_8.r suffix589 = some suffix1115
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_7_0_8_b17_b0
            · exact ok_root_7_0_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_7_0_8_b17_b2
            · exact ok_root_7_0_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_7_0_8_b17_b4
            · exact ok_root_7_0_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_7_0_8_b17_b6
            · exact ok_root_7_0_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_7_0_8_b17_b8
            · exact ok_root_7_0_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_7_0_8_b17_b10
            · exact ok_root_7_0_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_7_0_8_b17_b12
            · exact ok_root_7_0_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix827)
            · exact ok_root_7_0_8_b17_b14
            · exact ok_root_7_0_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_7_0_8_b17_b16
            · exact ok_root_7_0_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_7_0_8_b17_b18
            · exact ok_root_7_0_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_0_8_b17_b20
            · exact ok_root_7_0_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_7_0_8_b17_b22
            · exact ok_root_7_0_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
            · exact ok_root_7_0_8_b17_b24
            · exact ok_root_7_0_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_7_0_8_b17_b26
            · exact ok_root_7_0_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_7_0_8_b17_b28
            · exact ok_root_7_0_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_7_0_8_b17_b30
            · exact ok_root_7_0_8_b17_b31

private theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.l suffix1115 = some suffix1116 := by decide +kernel

private theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_8.r suffix1116 = some suffix1333 := by decide +kernel

private theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_8.l suffix1333 = some suffix1340 := by decide +kernel

private theorem ok_root_7_0_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.l suffix1341 = some suffix1363 := by decide +kernel

private theorem ok_root_7_0_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.r suffix1363 = some suffix1396 := by decide +kernel

private theorem ok_root_7_0_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.l suffix1396 = some suffix1419 := by decide +kernel

private theorem ok_root_7_0_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.r suffix1419 = some suffix1452 := by decide +kernel

private theorem ok_root_7_0_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.l suffix1452 = some suffix1453 := by decide +kernel

private theorem ok_root_7_0_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.r suffix1453 = some suffix1472 := by decide +kernel

private theorem ok_root_7_0_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_8.r.l suffix1472 = some suffix1473 := by decide +kernel

private theorem ok_root_7_0_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_8.r.r suffix1473 = some suffix1497 := by decide +kernel

private theorem ok_root_7_0_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_8.r.l suffix1497 = some suffix1518 := by decide +kernel

private theorem ok_root_7_0_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_8.r.r suffix1518 = some suffix1551 := by decide +kernel

private theorem ok_root_7_0_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_8.r.l suffix1551 = some suffix1575 := by decide +kernel

private theorem ok_root_7_0_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_8.r.r suffix1575 = some suffix1608 := by decide +kernel

private theorem ok_root_7_0_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_8.r.l suffix1608 = some suffix1609 := by decide +kernel

private theorem ok_root_7_0_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_8.r.r suffix1609 = some suffix1620 := by decide +kernel

private theorem ok_root_7_0_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_8.r.l suffix1620 = some suffix1621 := by decide +kernel

private theorem ok_root_7_0_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_8.r.r suffix1621 = some suffix1644 := by decide +kernel

private theorem ok_root_7_0_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.l suffix1644 = some suffix1651 := by decide +kernel

private theorem ok_root_7_0_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_8.r.r suffix1651 = some suffix1676 := by decide +kernel

private theorem ok_root_7_0_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.l suffix1676 = some suffix1694 := by decide +kernel

private theorem ok_root_7_0_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_8.r.r suffix1694 = some suffix1727 := by decide +kernel

private theorem ok_root_7_0_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.l suffix1727 = some suffix1727 := by decide +kernel

private theorem ok_root_7_0_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_8.r.r suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_7_0_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_8.r.l suffix1728 = some suffix1729 := by decide +kernel

private theorem ok_root_7_0_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_8.r.r suffix1729 = some suffix1751 := by decide +kernel

private theorem ok_root_7_0_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_8.r.l suffix1751 = some suffix1762 := by decide +kernel

private theorem ok_root_7_0_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_8.r.r suffix1762 = some suffix1793 := by decide +kernel

private theorem ok_root_7_0_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_8.r.l suffix1793 = some suffix1817 := by decide +kernel

private theorem ok_root_7_0_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_8.r.r suffix1817 = some suffix1850 := by decide +kernel

private theorem ok_root_7_0_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_8.r.l suffix1850 = some suffix1851 := by decide +kernel

private theorem ok_root_7_0_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_8.r.r suffix1851 = some suffix1852 := by decide +kernel

private theorem ok_root_7_0_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_8.r.l suffix1852 = some suffix1853 := by decide +kernel

private theorem ok_root_7_0_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_8.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_8.r.r suffix1853 = some suffix1878 := by decide +kernel

private theorem ok_root_7_0_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_8.r suffix1340 = some suffix1878 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.r T4_0.l T5_8.r suffix1341 = some suffix1878
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1644)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_7_0_8_b21_b0
            · exact ok_root_7_0_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
            · exact ok_root_7_0_8_b21_b2
            · exact ok_root_7_0_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
            · exact ok_root_7_0_8_b21_b4
            · exact ok_root_7_0_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_7_0_8_b21_b6
            · exact ok_root_7_0_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_7_0_8_b21_b8
            · exact ok_root_7_0_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
            · exact ok_root_7_0_8_b21_b10
            · exact ok_root_7_0_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
            · exact ok_root_7_0_8_b21_b12
            · exact ok_root_7_0_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
            · exact ok_root_7_0_8_b21_b14
            · exact ok_root_7_0_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1651)
            · exact ok_root_7_0_8_b21_b16
            · exact ok_root_7_0_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_7_0_8_b21_b18
            · exact ok_root_7_0_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
            · exact ok_root_7_0_8_b21_b20
            · exact ok_root_7_0_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_7_0_8_b21_b22
            · exact ok_root_7_0_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
            · exact ok_root_7_0_8_b21_b24
            · exact ok_root_7_0_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_7_0_8_b21_b26
            · exact ok_root_7_0_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1851)
            · exact ok_root_7_0_8_b21_b28
            · exact ok_root_7_0_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_7_0_8_b21_b30
            · exact ok_root_7_0_8_b21_b31

private theorem ok_root_7_0_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.l T3_7.r T4_0.r T5_8.l suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_7_0_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.l T3_7.r T4_0.r T5_8.r suffix1879 = some suffix2119 := by decide +kernel

private theorem ok_root_7_0_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_7.l T4_0.l T5_8.l suffix2119 = some suffix2126 := by decide +kernel

private theorem ok_root_7_0_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_7.l T4_0.l T5_8.r suffix2126 = some suffix2257 := by decide +kernel

private theorem ok_root_7_0_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_7.l T4_0.r T5_8.l suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_7_0_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_7.l T4_0.r T5_8.r suffix2258 = some suffix2307 := by decide +kernel

private theorem ok_root_7_0_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_6.r T3_7.r T4_0.l T5_8.l suffix2307 = some suffix2308 := by decide +kernel

private theorem ok_root_7_0_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_6.r T3_7.r T4_0.l T5_8.r suffix2308 = some suffix2431 := by decide +kernel

private theorem ok_root_7_0_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_6.r T3_7.r T4_0.r T5_8.l suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_7_0_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_6.r T3_7.r T4_0.r T5_8.r suffix2432 = some suffix2506 := by decide +kernel

private theorem ok_root_7_0_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_8.v) T1_10 T2_6 T3_7 T4_0 T5_8 suffix274 = some suffix2506 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_6 T3_7 T4_0 T5_8 suffix275 = some suffix2506
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_7_0_8_b0
            · exact ok_root_7_0_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_7_0_8_b2
            · exact ok_root_7_0_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix410)
            · exact ok_root_7_0_8_b4
            · exact ok_root_7_0_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_7_0_8_b6
            · exact ok_root_7_0_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_7_0_8_b8
            · exact ok_root_7_0_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
            · exact ok_root_7_0_8_b10
            · exact ok_root_7_0_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_7_0_8_b12
            · exact ok_root_7_0_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_7_0_8_b14
            · exact ok_root_7_0_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_7_0_8_b16
            · exact ok_root_7_0_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_7_0_8_b18
            · exact ok_root_7_0_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1340)
            · exact ok_root_7_0_8_b20
            · exact ok_root_7_0_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
            · exact ok_root_7_0_8_b22
            · exact ok_root_7_0_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_7_0_8_b24
            · exact ok_root_7_0_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_7_0_8_b26
            · exact ok_root_7_0_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2308)
            · exact ok_root_7_0_8_b28
            · exact ok_root_7_0_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_7_0_8_b30
            · exact ok_root_7_0_8_b31

private theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_9.l suffix2507 = some suffix2639 := by decide +kernel

private theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_6.l T3_7.l T4_0.l T5_9.r suffix2639 = some suffix2642 := by decide +kernel

private theorem ok_root_7_0_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_9.l suffix2642 = some suffix2649 := by decide +kernel

private theorem ok_root_7_0_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_6.l T3_7.l T4_0.r T5_9.r suffix2649 = some suffix2650 := by decide +kernel

private theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_9.l suffix2650 = some suffix2883 := by decide +kernel

private theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_6.l T3_7.r T4_0.l T5_9.r suffix2883 = some suffix2890 := by decide +kernel

private theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_9.l suffix2890 = some suffix2899 := by decide +kernel

private theorem ok_root_7_0_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_6.l T3_7.r T4_0.r T5_9.r suffix2899 = some suffix2900 := by decide +kernel

private theorem ok_root_7_0_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_9.l suffix2900 = some suffix2903 := by decide +kernel

private theorem ok_root_7_0_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_6.r T3_7.l T4_0.l T5_9.r suffix2903 = some suffix2903 := by decide +kernel

private theorem ok_root_7_0_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_9.l suffix2903 = some suffix2904 := by decide +kernel

private theorem ok_root_7_0_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_6.r T3_7.l T4_0.r T5_9.r suffix2904 = some suffix2904 := by decide +kernel

private theorem ok_root_7_0_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_9.l suffix2904 = some suffix2910 := by decide +kernel

private theorem ok_root_7_0_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_6.r T3_7.r T4_0.l T5_9.r suffix2910 = some suffix2911 := by decide +kernel

private theorem ok_root_7_0_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_9.l suffix2911 = some suffix2916 := by decide +kernel

private theorem ok_root_7_0_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_6.r T3_7.r T4_0.r T5_9.r suffix2916 = some suffix2917 := by decide +kernel

private theorem ok_root_7_0_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_9.l.l suffix2918 = some suffix2919 := by decide +kernel

private theorem ok_root_7_0_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.l T5_9.l.r suffix2919 = some suffix2920 := by decide +kernel

private theorem ok_root_7_0_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_9.l.l suffix2920 = some suffix2921 := by decide +kernel

private theorem ok_root_7_0_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.l.r T5_9.l.r suffix2921 = some suffix2922 := by decide +kernel

private theorem ok_root_7_0_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_9.l.l suffix2922 = some suffix2955 := by decide +kernel

private theorem ok_root_7_0_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.l T5_9.l.r suffix2955 = some suffix2985 := by decide +kernel

private theorem ok_root_7_0_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_9.l.l suffix2985 = some suffix3018 := by decide +kernel

private theorem ok_root_7_0_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.l.r T5_9.l.r suffix3018 = some suffix3051 := by decide +kernel

private theorem ok_root_7_0_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_9.l.l suffix3051 = some suffix3052 := by decide +kernel

private theorem ok_root_7_0_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.l T5_9.l.r suffix3052 = some suffix3053 := by decide +kernel

private theorem ok_root_7_0_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_9.l.l suffix3053 = some suffix3054 := by decide +kernel

private theorem ok_root_7_0_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.l.r T5_9.l.r suffix3054 = some suffix3055 := by decide +kernel

private theorem ok_root_7_0_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_9.l.l suffix3055 = some suffix3087 := by decide +kernel

private theorem ok_root_7_0_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.l T5_9.l.r suffix3087 = some suffix3104 := by decide +kernel

private theorem ok_root_7_0_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_9.l.l suffix3104 = some suffix3137 := by decide +kernel

private theorem ok_root_7_0_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.l.r T5_9.l.r suffix3137 = some suffix3167 := by decide +kernel

private theorem ok_root_7_0_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_9.l.l suffix3167 = some suffix3168 := by decide +kernel

private theorem ok_root_7_0_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.l T5_9.l.r suffix3168 = some suffix3169 := by decide +kernel

private theorem ok_root_7_0_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_9.l.l suffix3169 = some suffix3170 := by decide +kernel

private theorem ok_root_7_0_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.l.r T5_9.l.r suffix3170 = some suffix3171 := by decide +kernel

private theorem ok_root_7_0_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_9.l.l suffix3171 = some suffix3204 := by decide +kernel

private theorem ok_root_7_0_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.l T5_9.l.r suffix3204 = some suffix3237 := by decide +kernel

private theorem ok_root_7_0_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_9.l.l suffix3237 = some suffix3270 := by decide +kernel

private theorem ok_root_7_0_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.l.r T5_9.l.r suffix3270 = some suffix3303 := by decide +kernel

private theorem ok_root_7_0_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_9.l.l suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_7_0_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.l T5_9.l.r suffix3304 = some suffix3305 := by decide +kernel

private theorem ok_root_7_0_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_9.l.l suffix3305 = some suffix3306 := by decide +kernel

private theorem ok_root_7_0_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.l.r T5_9.l.r suffix3306 = some suffix3307 := by decide +kernel

private theorem ok_root_7_0_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_9.l.l suffix3307 = some suffix3340 := by decide +kernel

private theorem ok_root_7_0_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.l T5_9.l.r suffix3340 = some suffix3366 := by decide +kernel

private theorem ok_root_7_0_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_9.l.l suffix3366 = some suffix3399 := by decide +kernel

private theorem ok_root_7_0_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.l.r T5_9.l.r suffix3399 = some suffix3432 := by decide +kernel

private theorem ok_root_7_0_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_9.l suffix2917 = some suffix3432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.l T4_0.l T5_9.l suffix2918 = some suffix3432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_7_0_9_b16_b0
            · exact ok_root_7_0_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_7_0_9_b16_b2
            · exact ok_root_7_0_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
            · exact ok_root_7_0_9_b16_b4
            · exact ok_root_7_0_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
            · exact ok_root_7_0_9_b16_b6
            · exact ok_root_7_0_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
            · exact ok_root_7_0_9_b16_b8
            · exact ok_root_7_0_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3054)
            · exact ok_root_7_0_9_b16_b10
            · exact ok_root_7_0_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_7_0_9_b16_b12
            · exact ok_root_7_0_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
            · exact ok_root_7_0_9_b16_b14
            · exact ok_root_7_0_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
            · exact ok_root_7_0_9_b16_b16
            · exact ok_root_7_0_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
            · exact ok_root_7_0_9_b16_b18
            · exact ok_root_7_0_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_7_0_9_b16_b20
            · exact ok_root_7_0_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
            · exact ok_root_7_0_9_b16_b22
            · exact ok_root_7_0_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_7_0_9_b16_b24
            · exact ok_root_7_0_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_7_0_9_b16_b26
            · exact ok_root_7_0_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_7_0_9_b16_b28
            · exact ok_root_7_0_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
            · exact ok_root_7_0_9_b16_b30
            · exact ok_root_7_0_9_b16_b31

private theorem ok_root_7_0_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_6.l T3_7.l T4_0.l T5_9.r suffix3432 = some suffix3561 := by decide +kernel

private theorem ok_root_7_0_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix3562 = some suffix3563 := by decide +kernel

private theorem ok_root_7_0_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix3563 = some suffix3564 := by decide +kernel

private theorem ok_root_7_0_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix3564 = some suffix3565 := by decide +kernel

private theorem ok_root_7_0_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix3565 = some suffix3565 := by decide +kernel

private theorem ok_root_7_0_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix3565 = some suffix3598 := by decide +kernel

private theorem ok_root_7_0_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix3598 = some suffix3629 := by decide +kernel

private theorem ok_root_7_0_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix3629 = some suffix3630 := by decide +kernel

private theorem ok_root_7_0_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix3630 = some suffix3631 := by decide +kernel

private theorem ok_root_7_0_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix3631 = some suffix3632 := by decide +kernel

private theorem ok_root_7_0_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix3632 = some suffix3633 := by decide +kernel

private theorem ok_root_7_0_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix3633 = some suffix3634 := by decide +kernel

private theorem ok_root_7_0_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r suffix3634 = some suffix3634 := by decide +kernel

private theorem ok_root_7_0_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l suffix3634 = some suffix3667 := by decide +kernel

private theorem ok_root_7_0_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r suffix3667 = some suffix3695 := by decide +kernel

private theorem ok_root_7_0_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l suffix3695 = some suffix3696 := by decide +kernel

private theorem ok_root_7_0_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r suffix3696 = some suffix3697 := by decide +kernel

private theorem ok_root_7_0_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix3697 = some suffix3698 := by decide +kernel

private theorem ok_root_7_0_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix3698 = some suffix3699 := by decide +kernel

private theorem ok_root_7_0_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix3699 = some suffix3700 := by decide +kernel

private theorem ok_root_7_0_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_7_0_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix3701 = some suffix3734 := by decide +kernel

private theorem ok_root_7_0_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix3734 = some suffix3767 := by decide +kernel

private theorem ok_root_7_0_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix3767 = some suffix3798 := by decide +kernel

private theorem ok_root_7_0_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix3798 = some suffix3828 := by decide +kernel

private theorem ok_root_7_0_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix3828 = some suffix3829 := by decide +kernel

private theorem ok_root_7_0_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix3829 = some suffix3830 := by decide +kernel

private theorem ok_root_7_0_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_7_0_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r suffix3831 = some suffix3832 := by decide +kernel

private theorem ok_root_7_0_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l suffix3832 = some suffix3865 := by decide +kernel

private theorem ok_root_7_0_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r suffix3865 = some suffix3898 := by decide +kernel

private theorem ok_root_7_0_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l suffix3898 = some suffix3931 := by decide +kernel

private theorem ok_root_7_0_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r suffix3931 = some suffix3962 := by decide +kernel

private theorem ok_root_7_0_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_9.l suffix3561 = some suffix3962 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.l T4_0.r T5_9.l suffix3562 = some suffix3962
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
            · exact ok_root_7_0_9_b18_b0
            · exact ok_root_7_0_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
            · exact ok_root_7_0_9_b18_b2
            · exact ok_root_7_0_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
            · exact ok_root_7_0_9_b18_b4
            · exact ok_root_7_0_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3630)
            · exact ok_root_7_0_9_b18_b6
            · exact ok_root_7_0_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3632)
            · exact ok_root_7_0_9_b18_b8
            · exact ok_root_7_0_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
            · exact ok_root_7_0_9_b18_b10
            · exact ok_root_7_0_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_7_0_9_b18_b12
            · exact ok_root_7_0_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3696)
            · exact ok_root_7_0_9_b18_b14
            · exact ok_root_7_0_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3698)
            · exact ok_root_7_0_9_b18_b16
            · exact ok_root_7_0_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
            · exact ok_root_7_0_9_b18_b18
            · exact ok_root_7_0_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
            · exact ok_root_7_0_9_b18_b20
            · exact ok_root_7_0_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
            · exact ok_root_7_0_9_b18_b22
            · exact ok_root_7_0_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
            · exact ok_root_7_0_9_b18_b24
            · exact ok_root_7_0_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
            · exact ok_root_7_0_9_b18_b26
            · exact ok_root_7_0_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_7_0_9_b18_b28
            · exact ok_root_7_0_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_7_0_9_b18_b30
            · exact ok_root_7_0_9_b18_b31

private theorem ok_root_7_0_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_6.l T3_7.l T4_0.r T5_9.r suffix3962 = some suffix4092 := by decide +kernel

private theorem ok_root_7_0_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.l suffix4093 = some suffix4126 := by decide +kernel

private theorem ok_root_7_0_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.r suffix4126 = some suffix4159 := by decide +kernel

private theorem ok_root_7_0_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.l suffix4159 = some suffix4192 := by decide +kernel

private theorem ok_root_7_0_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.r suffix4192 = some suffix4225 := by decide +kernel

private theorem ok_root_7_0_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.l suffix4225 = some suffix4253 := by decide +kernel

private theorem ok_root_7_0_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.r suffix4253 = some suffix4280 := by decide +kernel

private theorem ok_root_7_0_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.l suffix4280 = some suffix4313 := by decide +kernel

private theorem ok_root_7_0_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.r suffix4313 = some suffix4346 := by decide +kernel

private theorem ok_root_7_0_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.l suffix4346 = some suffix4379 := by decide +kernel

private theorem ok_root_7_0_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.r suffix4379 = some suffix4405 := by decide +kernel

private theorem ok_root_7_0_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.l suffix4405 = some suffix4438 := by decide +kernel

private theorem ok_root_7_0_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.r suffix4438 = some suffix4471 := by decide +kernel

private theorem ok_root_7_0_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.l suffix4471 = some suffix4490 := by decide +kernel

private theorem ok_root_7_0_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.r suffix4490 = some suffix4498 := by decide +kernel

private theorem ok_root_7_0_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.l suffix4498 = some suffix4531 := by decide +kernel

private theorem ok_root_7_0_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r suffix4531 = some suffix4561 := by decide +kernel

private theorem ok_root_7_0_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.l suffix4561 = some suffix4594 := by decide +kernel

private theorem ok_root_7_0_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.l.r suffix4594 = some suffix4627 := by decide +kernel

private theorem ok_root_7_0_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.l suffix4627 = some suffix4660 := by decide +kernel

private theorem ok_root_7_0_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.l.r suffix4660 = some suffix4693 := by decide +kernel

private theorem ok_root_7_0_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.l suffix4693 = some suffix4694 := by decide +kernel

private theorem ok_root_7_0_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.l.r suffix4694 = some suffix4720 := by decide +kernel

private theorem ok_root_7_0_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.l suffix4720 = some suffix4753 := by decide +kernel

private theorem ok_root_7_0_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.l.r suffix4753 = some suffix4786 := by decide +kernel

private theorem ok_root_7_0_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.l suffix4786 = some suffix4819 := by decide +kernel

private theorem ok_root_7_0_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.l.r suffix4819 = some suffix4848 := by decide +kernel

private theorem ok_root_7_0_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.l suffix4848 = some suffix4881 := by decide +kernel

private theorem ok_root_7_0_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.l.r suffix4881 = some suffix4914 := by decide +kernel

private theorem ok_root_7_0_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.l suffix4914 = some suffix4935 := by decide +kernel

private theorem ok_root_7_0_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.l.r suffix4935 = some suffix4952 := by decide +kernel

private theorem ok_root_7_0_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.l suffix4952 = some suffix4985 := by decide +kernel

private theorem ok_root_7_0_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.l.r suffix4985 = some suffix5018 := by decide +kernel

private theorem ok_root_7_0_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_9.l suffix4092 = some suffix5018 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.r T4_0.l T5_9.l suffix4093 = some suffix5018
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_7_0_9_b20_b0
            · exact ok_root_7_0_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
            · exact ok_root_7_0_9_b20_b2
            · exact ok_root_7_0_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4253)
            · exact ok_root_7_0_9_b20_b4
            · exact ok_root_7_0_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
            · exact ok_root_7_0_9_b20_b6
            · exact ok_root_7_0_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4379)
            · exact ok_root_7_0_9_b20_b8
            · exact ok_root_7_0_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
            · exact ok_root_7_0_9_b20_b10
            · exact ok_root_7_0_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_7_0_9_b20_b12
            · exact ok_root_7_0_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4531)
            · exact ok_root_7_0_9_b20_b14
            · exact ok_root_7_0_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4786)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
            · exact ok_root_7_0_9_b20_b16
            · exact ok_root_7_0_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
            · exact ok_root_7_0_9_b20_b18
            · exact ok_root_7_0_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4694)
            · exact ok_root_7_0_9_b20_b20
            · exact ok_root_7_0_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
            · exact ok_root_7_0_9_b20_b22
            · exact ok_root_7_0_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
            · exact ok_root_7_0_9_b20_b24
            · exact ok_root_7_0_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
            · exact ok_root_7_0_9_b20_b26
            · exact ok_root_7_0_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
            · exact ok_root_7_0_9_b20_b28
            · exact ok_root_7_0_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4985)
            · exact ok_root_7_0_9_b20_b30
            · exact ok_root_7_0_9_b20_b31

private theorem ok_root_7_0_9_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.r.l suffix5019 = some suffix5038 := by decide +kernel

private theorem ok_root_7_0_9_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.l T5_9.r.r suffix5038 = some suffix5039 := by decide +kernel

private theorem ok_root_7_0_9_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.r.l suffix5039 = some suffix5064 := by decide +kernel

private theorem ok_root_7_0_9_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.l.r T5_9.r.r suffix5064 = some suffix5065 := by decide +kernel

private theorem ok_root_7_0_9_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.r.l suffix5065 = some suffix5072 := by decide +kernel

private theorem ok_root_7_0_9_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.l T5_9.r.r suffix5072 = some suffix5072 := by decide +kernel

private theorem ok_root_7_0_9_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.r.l suffix5072 = some suffix5093 := by decide +kernel

private theorem ok_root_7_0_9_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.l.r T5_9.r.r suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_7_0_9_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.r.l suffix5094 = some suffix5097 := by decide +kernel

private theorem ok_root_7_0_9_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.l T5_9.r.r suffix5097 = some suffix5097 := by decide +kernel

private theorem ok_root_7_0_9_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.r.l suffix5097 = some suffix5118 := by decide +kernel

private theorem ok_root_7_0_9_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.l.r T5_9.r.r suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_7_0_9_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.r.l suffix5119 = some suffix5121 := by decide +kernel

private theorem ok_root_7_0_9_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.l T5_9.r.r suffix5121 = some suffix5121 := by decide +kernel

private theorem ok_root_7_0_9_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.r.l suffix5121 = some suffix5136 := by decide +kernel

private theorem ok_root_7_0_9_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.l.r T5_9.r.r suffix5136 = some suffix5137 := by decide +kernel

private theorem ok_root_7_0_9_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.r.l suffix5137 = some suffix5162 := by decide +kernel

private theorem ok_root_7_0_9_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.l T5_9.r.r suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_7_0_9_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.r.l suffix5163 = some suffix5196 := by decide +kernel

private theorem ok_root_7_0_9_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.l.r T5_9.r.r suffix5196 = some suffix5214 := by decide +kernel

private theorem ok_root_7_0_9_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.r.l suffix5214 = some suffix5215 := by decide +kernel

private theorem ok_root_7_0_9_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.l T5_9.r.r suffix5215 = some suffix5216 := by decide +kernel

private theorem ok_root_7_0_9_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.r.l suffix5216 = some suffix5249 := by decide +kernel

private theorem ok_root_7_0_9_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.l.r T5_9.r.r suffix5249 = some suffix5250 := by decide +kernel

private theorem ok_root_7_0_9_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.r.l suffix5250 = some suffix5263 := by decide +kernel

private theorem ok_root_7_0_9_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.l T5_9.r.r suffix5263 = some suffix5263 := by decide +kernel

private theorem ok_root_7_0_9_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.r.l suffix5263 = some suffix5296 := by decide +kernel

private theorem ok_root_7_0_9_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.l.r T5_9.r.r suffix5296 = some suffix5305 := by decide +kernel

private theorem ok_root_7_0_9_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.r.l suffix5305 = some suffix5306 := by decide +kernel

private theorem ok_root_7_0_9_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.l T5_9.r.r suffix5306 = some suffix5306 := by decide +kernel

private theorem ok_root_7_0_9_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.r.l suffix5306 = some suffix5338 := by decide +kernel

private theorem ok_root_7_0_9_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.l.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.l.r T5_9.r.r suffix5338 = some suffix5339 := by decide +kernel

private theorem ok_root_7_0_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_6.l T3_7.r T4_0.l T5_9.r suffix5018 = some suffix5339 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.r T4_0.l T5_9.r suffix5019 = some suffix5339
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5038)
            · exact ok_root_7_0_9_b21_b0
            · exact ok_root_7_0_9_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_7_0_9_b21_b2
            · exact ok_root_7_0_9_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_7_0_9_b21_b4
            · exact ok_root_7_0_9_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
            · exact ok_root_7_0_9_b21_b6
            · exact ok_root_7_0_9_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
            · exact ok_root_7_0_9_b21_b8
            · exact ok_root_7_0_9_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
            · exact ok_root_7_0_9_b21_b10
            · exact ok_root_7_0_9_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_7_0_9_b21_b12
            · exact ok_root_7_0_9_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5136)
            · exact ok_root_7_0_9_b21_b14
            · exact ok_root_7_0_9_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
            · exact ok_root_7_0_9_b21_b16
            · exact ok_root_7_0_9_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
            · exact ok_root_7_0_9_b21_b18
            · exact ok_root_7_0_9_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
            · exact ok_root_7_0_9_b21_b20
            · exact ok_root_7_0_9_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5249)
            · exact ok_root_7_0_9_b21_b22
            · exact ok_root_7_0_9_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5263)
            · exact ok_root_7_0_9_b21_b24
            · exact ok_root_7_0_9_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_7_0_9_b21_b26
            · exact ok_root_7_0_9_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
            · exact ok_root_7_0_9_b21_b28
            · exact ok_root_7_0_9_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_7_0_9_b21_b30
            · exact ok_root_7_0_9_b21_b31

private theorem ok_root_7_0_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix5340 = some suffix5373 := by decide +kernel

private theorem ok_root_7_0_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix5373 = some suffix5406 := by decide +kernel

private theorem ok_root_7_0_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix5406 = some suffix5407 := by decide +kernel

private theorem ok_root_7_0_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix5407 = some suffix5408 := by decide +kernel

private theorem ok_root_7_0_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix5408 = some suffix5409 := by decide +kernel

private theorem ok_root_7_0_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix5409 = some suffix5437 := by decide +kernel

private theorem ok_root_7_0_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix5437 = some suffix5438 := by decide +kernel

private theorem ok_root_7_0_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix5438 = some suffix5439 := by decide +kernel

private theorem ok_root_7_0_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix5439 = some suffix5472 := by decide +kernel

private theorem ok_root_7_0_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix5472 = some suffix5505 := by decide +kernel

private theorem ok_root_7_0_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix5505 = some suffix5506 := by decide +kernel

private theorem ok_root_7_0_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix5506 = some suffix5507 := by decide +kernel

private theorem ok_root_7_0_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix5507 = some suffix5508 := by decide +kernel

private theorem ok_root_7_0_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix5508 = some suffix5538 := by decide +kernel

private theorem ok_root_7_0_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix5538 = some suffix5539 := by decide +kernel

private theorem ok_root_7_0_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix5539 = some suffix5540 := by decide +kernel

private theorem ok_root_7_0_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.l suffix5540 = some suffix5573 := by decide +kernel

private theorem ok_root_7_0_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.l.r suffix5573 = some suffix5606 := by decide +kernel

private theorem ok_root_7_0_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.l suffix5606 = some suffix5638 := by decide +kernel

private theorem ok_root_7_0_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.l.r suffix5638 = some suffix5671 := by decide +kernel

private theorem ok_root_7_0_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.l suffix5671 = some suffix5704 := by decide +kernel

private theorem ok_root_7_0_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.l.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_7_0_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.l suffix5737 = some suffix5738 := by decide +kernel

private theorem ok_root_7_0_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.l.r suffix5738 = some suffix5739 := by decide +kernel

private theorem ok_root_7_0_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.l suffix5739 = some suffix5772 := by decide +kernel

private theorem ok_root_7_0_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.l.r suffix5772 = some suffix5805 := by decide +kernel

private theorem ok_root_7_0_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.l suffix5805 = some suffix5838 := by decide +kernel

private theorem ok_root_7_0_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.l.r suffix5838 = some suffix5871 := by decide +kernel

private theorem ok_root_7_0_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.l suffix5871 = some suffix5904 := by decide +kernel

private theorem ok_root_7_0_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.l.r suffix5904 = some suffix5937 := by decide +kernel

private theorem ok_root_7_0_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.l suffix5937 = some suffix5938 := by decide +kernel

private theorem ok_root_7_0_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.l.r suffix5938 = some suffix5939 := by decide +kernel

private theorem ok_root_7_0_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_6.l T3_7.r T4_0.r T5_9.l suffix5339 = some suffix5939 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.r T4_0.r T5_9.l suffix5340 = some suffix5939
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5373)
            · exact ok_root_7_0_9_b22_b0
            · exact ok_root_7_0_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
            · exact ok_root_7_0_9_b22_b2
            · exact ok_root_7_0_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5409)
            · exact ok_root_7_0_9_b22_b4
            · exact ok_root_7_0_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_7_0_9_b22_b6
            · exact ok_root_7_0_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_7_0_9_b22_b8
            · exact ok_root_7_0_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5506)
            · exact ok_root_7_0_9_b22_b10
            · exact ok_root_7_0_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_7_0_9_b22_b12
            · exact ok_root_7_0_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
            · exact ok_root_7_0_9_b22_b14
            · exact ok_root_7_0_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5573)
            · exact ok_root_7_0_9_b22_b16
            · exact ok_root_7_0_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
            · exact ok_root_7_0_9_b22_b18
            · exact ok_root_7_0_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_7_0_9_b22_b20
            · exact ok_root_7_0_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
            · exact ok_root_7_0_9_b22_b22
            · exact ok_root_7_0_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
            · exact ok_root_7_0_9_b22_b24
            · exact ok_root_7_0_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_7_0_9_b22_b26
            · exact ok_root_7_0_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_7_0_9_b22_b28
            · exact ok_root_7_0_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
            · exact ok_root_7_0_9_b22_b30
            · exact ok_root_7_0_9_b22_b31

private theorem ok_root_7_0_9_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix5940 = some suffix5960 := by decide +kernel

private theorem ok_root_7_0_9_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix5960 = some suffix5961 := by decide +kernel

private theorem ok_root_7_0_9_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix5961 = some suffix5962 := by decide +kernel

private theorem ok_root_7_0_9_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix5962 = some suffix5962 := by decide +kernel

private theorem ok_root_7_0_9_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix5962 = some suffix5963 := by decide +kernel

private theorem ok_root_7_0_9_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix5963 = some suffix5964 := by decide +kernel

private theorem ok_root_7_0_9_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix5964 = some suffix5965 := by decide +kernel

private theorem ok_root_7_0_9_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix5965 = some suffix5965 := by decide +kernel

private theorem ok_root_7_0_9_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix5965 = some suffix5984 := by decide +kernel

private theorem ok_root_7_0_9_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r suffix5984 = some suffix5985 := by decide +kernel

private theorem ok_root_7_0_9_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l suffix5985 = some suffix5986 := by decide +kernel

private theorem ok_root_7_0_9_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r suffix5986 = some suffix5986 := by decide +kernel

private theorem ok_root_7_0_9_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l suffix5986 = some suffix5987 := by decide +kernel

private theorem ok_root_7_0_9_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r suffix5987 = some suffix5988 := by decide +kernel

private theorem ok_root_7_0_9_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l suffix5988 = some suffix5989 := by decide +kernel

private theorem ok_root_7_0_9_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.l T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r suffix5989 = some suffix5989 := by decide +kernel

private theorem ok_root_7_0_9_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.l suffix5989 = some suffix6022 := by decide +kernel

private theorem ok_root_7_0_9_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.l T5_9.r.r suffix6022 = some suffix6043 := by decide +kernel

private theorem ok_root_7_0_9_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.l suffix6043 = some suffix6070 := by decide +kernel

private theorem ok_root_7_0_9_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.l T4_0.r.r T5_9.r.r suffix6070 = some suffix6076 := by decide +kernel

private theorem ok_root_7_0_9_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.l suffix6076 = some suffix6108 := by decide +kernel

private theorem ok_root_7_0_9_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.l T5_9.r.r suffix6108 = some suffix6121 := by decide +kernel

private theorem ok_root_7_0_9_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.l suffix6121 = some suffix6122 := by decide +kernel

private theorem ok_root_7_0_9_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.l T3_7.r.r T4_0.r.r T5_9.r.r suffix6122 = some suffix6123 := by decide +kernel

private theorem ok_root_7_0_9_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.l suffix6123 = some suffix6156 := by decide +kernel

private theorem ok_root_7_0_9_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.l T5_9.r.r suffix6156 = some suffix6173 := by decide +kernel

private theorem ok_root_7_0_9_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.l suffix6173 = some suffix6204 := by decide +kernel

private theorem ok_root_7_0_9_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.l T4_0.r.r T5_9.r.r suffix6204 = some suffix6211 := by decide +kernel

private theorem ok_root_7_0_9_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.l suffix6211 = some suffix6244 := by decide +kernel

private theorem ok_root_7_0_9_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.l T5_9.r.r suffix6244 = some suffix6263 := by decide +kernel

private theorem ok_root_7_0_9_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.l.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.l suffix6263 = some suffix6264 := by decide +kernel

private theorem ok_root_7_0_9_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.r.r.v) T1_10.r.r T2_6.l.r T3_7.r.r T4_0.r.r T5_9.r.r suffix6264 = some suffix6265 := by decide +kernel

private theorem ok_root_7_0_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_6.l T3_7.r T4_0.r T5_9.r suffix5939 = some suffix6265 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_7.r T4_0.r T5_9.r suffix5940 = some suffix6265
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
            · exact ok_root_7_0_9_b23_b0
            · exact ok_root_7_0_9_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
            · exact ok_root_7_0_9_b23_b2
            · exact ok_root_7_0_9_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5963)
            · exact ok_root_7_0_9_b23_b4
            · exact ok_root_7_0_9_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5965)
            · exact ok_root_7_0_9_b23_b6
            · exact ok_root_7_0_9_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5984)
            · exact ok_root_7_0_9_b23_b8
            · exact ok_root_7_0_9_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5986)
            · exact ok_root_7_0_9_b23_b10
            · exact ok_root_7_0_9_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
            · exact ok_root_7_0_9_b23_b12
            · exact ok_root_7_0_9_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
            · exact ok_root_7_0_9_b23_b14
            · exact ok_root_7_0_9_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6123)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_7_0_9_b23_b16
            · exact ok_root_7_0_9_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6070)
            · exact ok_root_7_0_9_b23_b18
            · exact ok_root_7_0_9_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_7_0_9_b23_b20
            · exact ok_root_7_0_9_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
            · exact ok_root_7_0_9_b23_b22
            · exact ok_root_7_0_9_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_7_0_9_b23_b24
            · exact ok_root_7_0_9_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_7_0_9_b23_b26
            · exact ok_root_7_0_9_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
            · exact ok_root_7_0_9_b23_b28
            · exact ok_root_7_0_9_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
            · exact ok_root_7_0_9_b23_b30
            · exact ok_root_7_0_9_b23_b31

private theorem ok_root_7_0_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_6.r T3_7.l T4_0.l T5_9.l suffix6265 = some suffix6384 := by decide +kernel

private theorem ok_root_7_0_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_6.r T3_7.l T4_0.l T5_9.r suffix6384 = some suffix6393 := by decide +kernel

private theorem ok_root_7_0_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_6.r T3_7.l T4_0.r T5_9.l suffix6393 = some suffix6529 := by decide +kernel

private theorem ok_root_7_0_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_6.r T3_7.l T4_0.r T5_9.r suffix6529 = some suffix6544 := by decide +kernel

private theorem ok_root_7_0_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_6.r T3_7.r T4_0.l T5_9.l suffix6544 = some suffix6781 := by decide +kernel

private theorem ok_root_7_0_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_6.r T3_7.r T4_0.l T5_9.r suffix6781 = some suffix6816 := by decide +kernel

private theorem ok_root_7_0_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.l suffix6817 = some suffix6846 := by decide +kernel

private theorem ok_root_7_0_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.r suffix6846 = some suffix6869 := by decide +kernel

private theorem ok_root_7_0_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.l suffix6869 = some suffix6870 := by decide +kernel

private theorem ok_root_7_0_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.r suffix6870 = some suffix6871 := by decide +kernel

private theorem ok_root_7_0_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.l suffix6871 = some suffix6872 := by decide +kernel

private theorem ok_root_7_0_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.r suffix6872 = some suffix6873 := by decide +kernel

private theorem ok_root_7_0_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.l suffix6873 = some suffix6874 := by decide +kernel

private theorem ok_root_7_0_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.r suffix6874 = some suffix6875 := by decide +kernel

private theorem ok_root_7_0_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.l suffix6875 = some suffix6876 := by decide +kernel

private theorem ok_root_7_0_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.r suffix6876 = some suffix6877 := by decide +kernel

private theorem ok_root_7_0_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.l suffix6877 = some suffix6878 := by decide +kernel

private theorem ok_root_7_0_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.r suffix6878 = some suffix6879 := by decide +kernel

private theorem ok_root_7_0_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.l suffix6879 = some suffix6880 := by decide +kernel

private theorem ok_root_7_0_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.r suffix6880 = some suffix6881 := by decide +kernel

private theorem ok_root_7_0_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.l suffix6881 = some suffix6881 := by decide +kernel

private theorem ok_root_7_0_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.l T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.r suffix6881 = some suffix6882 := by decide +kernel

private theorem ok_root_7_0_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.l suffix6882 = some suffix6915 := by decide +kernel

private theorem ok_root_7_0_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.l T3_7.r.l T4_0.r.l T5_9.l.r suffix6915 = some suffix6948 := by decide +kernel

private theorem ok_root_7_0_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.l suffix6948 = some suffix6975 := by decide +kernel

private theorem ok_root_7_0_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.l T3_7.r.l T4_0.r.r T5_9.l.r suffix6975 = some suffix7008 := by decide +kernel

private theorem ok_root_7_0_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.l suffix7008 = some suffix7040 := by decide +kernel

private theorem ok_root_7_0_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.l T3_7.r.r T4_0.r.l T5_9.l.r suffix7040 = some suffix7073 := by decide +kernel

private theorem ok_root_7_0_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.l suffix7073 = some suffix7074 := by decide +kernel

private theorem ok_root_7_0_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.l T3_7.r.r T4_0.r.r T5_9.l.r suffix7074 = some suffix7075 := by decide +kernel

private theorem ok_root_7_0_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.l suffix7075 = some suffix7099 := by decide +kernel

private theorem ok_root_7_0_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.r T3_7.r.l T4_0.r.l T5_9.l.r suffix7099 = some suffix7120 := by decide +kernel

private theorem ok_root_7_0_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.l suffix7120 = some suffix7121 := by decide +kernel

private theorem ok_root_7_0_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.r T3_7.r.l T4_0.r.r T5_9.l.r suffix7121 = some suffix7122 := by decide +kernel

private theorem ok_root_7_0_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.l suffix7122 = some suffix7123 := by decide +kernel

private theorem ok_root_7_0_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.r T3_7.r.r T4_0.r.l T5_9.l.r suffix7123 = some suffix7124 := by decide +kernel

private theorem ok_root_7_0_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_10.r.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.l suffix7124 = some suffix7125 := by decide +kernel

private theorem ok_root_7_0_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_10.r.r T2_6.r.r T3_7.r.r T4_0.r.r T5_9.l.r suffix7125 = some suffix7126 := by decide +kernel

private theorem ok_root_7_0_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_6.r T3_7.r T4_0.r T5_9.l suffix6816 = some suffix7126 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.r T3_7.r T4_0.r T5_9.l suffix6817 = some suffix7126
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6846)
            · exact ok_root_7_0_9_b30_b0
            · exact ok_root_7_0_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
            · exact ok_root_7_0_9_b30_b2
            · exact ok_root_7_0_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6872)
            · exact ok_root_7_0_9_b30_b4
            · exact ok_root_7_0_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
            · exact ok_root_7_0_9_b30_b6
            · exact ok_root_7_0_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6876)
            · exact ok_root_7_0_9_b30_b8
            · exact ok_root_7_0_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6878)
            · exact ok_root_7_0_9_b30_b10
            · exact ok_root_7_0_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6880)
            · exact ok_root_7_0_9_b30_b12
            · exact ok_root_7_0_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6881)
            · exact ok_root_7_0_9_b30_b14
            · exact ok_root_7_0_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
            · exact ok_root_7_0_9_b30_b16
            · exact ok_root_7_0_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
            · exact ok_root_7_0_9_b30_b18
            · exact ok_root_7_0_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7040)
            · exact ok_root_7_0_9_b30_b20
            · exact ok_root_7_0_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
            · exact ok_root_7_0_9_b30_b22
            · exact ok_root_7_0_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
            · exact ok_root_7_0_9_b30_b24
            · exact ok_root_7_0_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
            · exact ok_root_7_0_9_b30_b26
            · exact ok_root_7_0_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7123)
            · exact ok_root_7_0_9_b30_b28
            · exact ok_root_7_0_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7125)
            · exact ok_root_7_0_9_b30_b30
            · exact ok_root_7_0_9_b30_b31

private theorem ok_root_7_0_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_6.r T3_7.r T4_0.r T5_9.r suffix7126 = some suffix7225 := by decide +kernel

private theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_10 T2_6 T3_7 T4_0 T5_9 suffix2506 = some suffix7225 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_6 T3_7 T4_0 T5_9 suffix2507 = some suffix7225
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2904)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5018)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6529)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7126)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

private theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix7225 = some suffix7234 := by decide +kernel

private theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix7234 = some suffix7234 := by decide +kernel

private theorem ok_root_7_0 : run_root_7 T4_0 suffix271 = some suffix7234 := by
  have h12 : allH [] run_root_7_0 suffix7234 = some suffix7234 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

private theorem ok_root_7_1 : run_root_7 T4_1 suffix7234 = some suffix7285 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix7285 = some suffix7287 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix7287 = some suffix7288 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix7288 = some suffix7290 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix7290 = some suffix7293 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix7293 = some suffix7294 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix7294 = some suffix7294 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix7294 = some suffix7294 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix7294 = some suffix7296 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix7296 = some suffix7301 := by decide +kernel

private noncomputable def run_root_7_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_7.v).add T4_11.v).add v.v) T1_10 T2_6 T3_7 T4_11 v

private theorem ok_root_7_11_0 : run_root_7_11 T5_0 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_1 : run_root_7_11 T5_1 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_2 : run_root_7_11 T5_2 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_3 : run_root_7_11 T5_3 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_4 : run_root_7_11 T5_4 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_5 : run_root_7_11 T5_5 suffix7301 = some suffix7301 := by decide +kernel

private theorem ok_root_7_11_6 : run_root_7_11 T5_6 suffix7301 = some suffix7302 := by decide +kernel

private theorem ok_root_7_11_7 : run_root_7_11 T5_7 suffix7302 = some suffix7306 := by decide +kernel

private theorem ok_root_7_11_8 : run_root_7_11 T5_8 suffix7306 = some suffix7487 := by decide +kernel

private theorem ok_root_7_11_9 : run_root_7_11 T5_9 suffix7487 = some suffix7589 := by decide +kernel

private theorem ok_root_7_11_10 : run_root_7_11 T5_10 suffix7589 = some suffix7590 := by decide +kernel

private theorem ok_root_7_11_11 : run_root_7_11 T5_11 suffix7590 = some suffix7590 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix7301 = some suffix7590 := by
  have h12 : allH [] run_root_7_11 suffix7590 = some suffix7590 := rfl
  have h11 := prepend (f := run_root_7_11) ok_root_7_11_11 h12
  have h10 := prepend (f := run_root_7_11) ok_root_7_11_10 h11
  have h9 := prepend (f := run_root_7_11) ok_root_7_11_9 h10
  have h8 := prepend (f := run_root_7_11) ok_root_7_11_8 h9
  have h7 := prepend (f := run_root_7_11) ok_root_7_11_7 h8
  have h6 := prepend (f := run_root_7_11) ok_root_7_11_6 h7
  have h5 := prepend (f := run_root_7_11) ok_root_7_11_5 h6
  have h4 := prepend (f := run_root_7_11) ok_root_7_11_4 h5
  have h3 := prepend (f := run_root_7_11) ok_root_7_11_3 h4
  have h2 := prepend (f := run_root_7_11) ok_root_7_11_2 h3
  have h1 := prepend (f := run_root_7_11) ok_root_7_11_1 h2
  have h0 := prepend (f := run_root_7_11) ok_root_7_11_0 h1
  exact h0

private theorem ok_root_7 : run_root T3_7 suffix271 = some suffix7590 := by
  have h12 : allH [] run_root_7 suffix7590 = some suffix7590 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_8.v).add v.v) T1_10 T2_6 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix7590 = some suffix7701 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix7701 = some suffix7708 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix7708 = some suffix7708 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix7708 = some suffix7708 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix7709 = some suffix7748 := by decide +kernel

private noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_8.v).add T4_6.v).add v.v) T1_10 T2_6 T3_8 T4_6 v

private theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix7748 = some suffix7748 := by decide +kernel

private theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix7748 = some suffix7753 := by decide +kernel

private theorem ok_root_8_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.l T4_6.l T5_7.l suffix7754 = some suffix7757 := by decide +kernel

private theorem ok_root_8_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.l T4_6.l T5_7.r suffix7757 = some suffix7758 := by decide +kernel

private theorem ok_root_8_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.l T4_6.r T5_7.l suffix7758 = some suffix7758 := by decide +kernel

private theorem ok_root_8_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.l T4_6.r T5_7.r suffix7758 = some suffix7758 := by decide +kernel

private theorem ok_root_8_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.r T4_6.l T5_7.l suffix7758 = some suffix7773 := by decide +kernel

private theorem ok_root_8_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.l T5_7.r suffix7773 = some suffix7787 := by decide +kernel

private theorem ok_root_8_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.l suffix7787 = some suffix7788 := by decide +kernel

private theorem ok_root_8_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.r suffix7788 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.l suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.r suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.l suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.r suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.l suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.r suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.l suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.r suffix7790 = some suffix7790 := by decide +kernel

private theorem ok_root_8_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.l suffix7790 = some suffix7794 := by decide +kernel

private theorem ok_root_8_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.r suffix7794 = some suffix7795 := by decide +kernel

private theorem ok_root_8_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.l suffix7795 = some suffix7796 := by decide +kernel

private theorem ok_root_8_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.r suffix7796 = some suffix7796 := by decide +kernel

private theorem ok_root_8_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.l suffix7796 = some suffix7962 := by decide +kernel

private theorem ok_root_8_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.r suffix7962 = some suffix8113 := by decide +kernel

private theorem ok_root_8_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.l suffix8113 = some suffix8149 := by decide +kernel

private theorem ok_root_8_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.r suffix8149 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.l suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.r suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.l suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.r suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.l suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.r suffix8194 = some suffix8195 := by decide +kernel

private theorem ok_root_8_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.l suffix8195 = some suffix8195 := by decide +kernel

private theorem ok_root_8_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.r suffix8195 = some suffix8195 := by decide +kernel

private theorem ok_root_8_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_8.v).add T4_6.v).add T5_7.v) T1_10 T2_6 T3_8 T4_6 T5_7 suffix7753 = some suffix8195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_6 T3_8 T4_6 T5_7 suffix7754 = some suffix8195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7757)
            · exact ok_root_8_6_7_b0
            · exact ok_root_8_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
            · exact ok_root_8_6_7_b2
            · exact ok_root_8_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
            · exact ok_root_8_6_7_b4
            · exact ok_root_8_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_8_6_7_b6
            · exact ok_root_8_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b8
            · exact ok_root_8_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b10
            · exact ok_root_8_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b12
            · exact ok_root_8_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b14
            · exact ok_root_8_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7794)
            · exact ok_root_8_6_7_b16
            · exact ok_root_8_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
            · exact ok_root_8_6_7_b18
            · exact ok_root_8_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_8_6_7_b20
            · exact ok_root_8_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
            · exact ok_root_8_6_7_b22
            · exact ok_root_8_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b24
            · exact ok_root_8_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b26
            · exact ok_root_8_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b28
            · exact ok_root_8_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
            · exact ok_root_8_6_7_b30
            · exact ok_root_8_6_7_b31

private theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix8195 = some suffix8199 := by decide +kernel

private theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix8199 = some suffix8199 := by decide +kernel

private theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix8199 = some suffix8199 := by decide +kernel

private theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix8199 = some suffix8199 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix7748 = some suffix8199 := by
  have h12 : allH [] run_root_8_6 suffix8199 = some suffix8199 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

private theorem ok_root_8_7 : run_root_8 T4_7 suffix8199 = some suffix8201 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix8201 = some suffix8202 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix8202 = some suffix8203 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix8203 = some suffix8203 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix8203 = some suffix8212 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix7590 = some suffix8212 := by
  have h12 : allH [] run_root_8 suffix8212 = some suffix8212 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_9.v).add v.v) T1_10 T2_6 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix8212 = some suffix8215 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix8215 = some suffix8216 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix8216 = some suffix8216 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix8216 = some suffix8216 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix8216 = some suffix8216 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix8216 = some suffix8257 := by decide +kernel

private noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_9.v).add T4_6.v).add v.v) T1_10 T2_6 T3_9 T4_6 v

private theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix8257 = some suffix8257 := by decide +kernel

private theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix8257 = some suffix8262 := by decide +kernel

private theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.l suffix8263 = some suffix8275 := by decide +kernel

private theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.r suffix8275 = some suffix8313 := by decide +kernel

private theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.l suffix8313 = some suffix8314 := by decide +kernel

private theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.r suffix8314 = some suffix8319 := by decide +kernel

private theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.l suffix8319 = some suffix8321 := by decide +kernel

private theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.r suffix8321 = some suffix8326 := by decide +kernel

private theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.l suffix8326 = some suffix8326 := by decide +kernel

private theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.r suffix8326 = some suffix8327 := by decide +kernel

private theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.l suffix8327 = some suffix8327 := by decide +kernel

private theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.r suffix8327 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.l suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.r suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.l suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.r suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.l suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.r suffix8328 = some suffix8328 := by decide +kernel

private theorem ok_root_9_6_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix8329 = some suffix8330 := by decide +kernel

private theorem ok_root_9_6_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix8330 = some suffix8363 := by decide +kernel

private theorem ok_root_9_6_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix8363 = some suffix8364 := by decide +kernel

private theorem ok_root_9_6_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix8364 = some suffix8397 := by decide +kernel

private theorem ok_root_9_6_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix8397 = some suffix8398 := by decide +kernel

private theorem ok_root_9_6_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.r suffix8398 = some suffix8423 := by decide +kernel

private theorem ok_root_9_6_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.l suffix8423 = some suffix8424 := by decide +kernel

private theorem ok_root_9_6_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.r suffix8424 = some suffix8455 := by decide +kernel

private theorem ok_root_9_6_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.l suffix8455 = some suffix8455 := by decide +kernel

private theorem ok_root_9_6_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.r suffix8455 = some suffix8456 := by decide +kernel

private theorem ok_root_9_6_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.l suffix8456 = some suffix8456 := by decide +kernel

private theorem ok_root_9_6_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.r suffix8456 = some suffix8457 := by decide +kernel

private theorem ok_root_9_6_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.l suffix8457 = some suffix8457 := by decide +kernel

private theorem ok_root_9_6_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.r suffix8457 = some suffix8458 := by decide +kernel

private theorem ok_root_9_6_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.l suffix8458 = some suffix8458 := by decide +kernel

private theorem ok_root_9_6_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.r suffix8458 = some suffix8459 := by decide +kernel

private theorem ok_root_9_6_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix8459 = some suffix8460 := by decide +kernel

private theorem ok_root_9_6_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix8460 = some suffix8493 := by decide +kernel

private theorem ok_root_9_6_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix8493 = some suffix8494 := by decide +kernel

private theorem ok_root_9_6_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix8494 = some suffix8527 := by decide +kernel

private theorem ok_root_9_6_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix8527 = some suffix8528 := by decide +kernel

private theorem ok_root_9_6_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.r suffix8528 = some suffix8559 := by decide +kernel

private theorem ok_root_9_6_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.l suffix8559 = some suffix8560 := by decide +kernel

private theorem ok_root_9_6_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.r suffix8560 = some suffix8593 := by decide +kernel

private theorem ok_root_9_6_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.l suffix8593 = some suffix8593 := by decide +kernel

private theorem ok_root_9_6_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.r suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_9_6_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.l suffix8594 = some suffix8595 := by decide +kernel

private theorem ok_root_9_6_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.r suffix8595 = some suffix8596 := by decide +kernel

private theorem ok_root_9_6_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.l suffix8596 = some suffix8596 := by decide +kernel

private theorem ok_root_9_6_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.r suffix8596 = some suffix8597 := by decide +kernel

private theorem ok_root_9_6_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.l suffix8597 = some suffix8598 := by decide +kernel

private theorem ok_root_9_6_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.r suffix8598 = some suffix8599 := by decide +kernel

private theorem ok_root_9_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_9.l T4_6.l T5_7.l suffix8328 = some suffix8599 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_9.l T4_6.l T5_7.l suffix8329 = some suffix8599
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8459)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
            · exact ok_root_9_6_7_b16_b0
            · exact ok_root_9_6_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8364)
            · exact ok_root_9_6_7_b16_b2
            · exact ok_root_9_6_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8398)
            · exact ok_root_9_6_7_b16_b4
            · exact ok_root_9_6_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
            · exact ok_root_9_6_7_b16_b6
            · exact ok_root_9_6_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
            · exact ok_root_9_6_7_b16_b8
            · exact ok_root_9_6_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
            · exact ok_root_9_6_7_b16_b10
            · exact ok_root_9_6_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
            · exact ok_root_9_6_7_b16_b12
            · exact ok_root_9_6_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
            · exact ok_root_9_6_7_b16_b14
            · exact ok_root_9_6_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8460)
            · exact ok_root_9_6_7_b16_b16
            · exact ok_root_9_6_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8494)
            · exact ok_root_9_6_7_b16_b18
            · exact ok_root_9_6_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_9_6_7_b16_b20
            · exact ok_root_9_6_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8560)
            · exact ok_root_9_6_7_b16_b22
            · exact ok_root_9_6_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
            · exact ok_root_9_6_7_b16_b24
            · exact ok_root_9_6_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
            · exact ok_root_9_6_7_b16_b26
            · exact ok_root_9_6_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
            · exact ok_root_9_6_7_b16_b28
            · exact ok_root_9_6_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8598)
            · exact ok_root_9_6_7_b16_b30
            · exact ok_root_9_6_7_b16_b31

private theorem ok_root_9_6_7_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.r.l suffix8600 = some suffix8633 := by decide +kernel

private theorem ok_root_9_6_7_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.r.r suffix8633 = some suffix8634 := by decide +kernel

private theorem ok_root_9_6_7_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.r.l suffix8634 = some suffix8667 := by decide +kernel

private theorem ok_root_9_6_7_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.r.r suffix8667 = some suffix8696 := by decide +kernel

private theorem ok_root_9_6_7_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.r.l suffix8696 = some suffix8729 := by decide +kernel

private theorem ok_root_9_6_7_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.r.r suffix8729 = some suffix8730 := by decide +kernel

private theorem ok_root_9_6_7_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.r.l suffix8730 = some suffix8763 := by decide +kernel

private theorem ok_root_9_6_7_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.r.r suffix8763 = some suffix8796 := by decide +kernel

private theorem ok_root_9_6_7_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.r.l suffix8796 = some suffix8797 := by decide +kernel

private theorem ok_root_9_6_7_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.r.r suffix8797 = some suffix8798 := by decide +kernel

private theorem ok_root_9_6_7_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.r.l suffix8798 = some suffix8799 := by decide +kernel

private theorem ok_root_9_6_7_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.r.r suffix8799 = some suffix8800 := by decide +kernel

private theorem ok_root_9_6_7_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.r.l suffix8800 = some suffix8801 := by decide +kernel

private theorem ok_root_9_6_7_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.r.r suffix8801 = some suffix8802 := by decide +kernel

private theorem ok_root_9_6_7_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.r.l suffix8802 = some suffix8803 := by decide +kernel

private theorem ok_root_9_6_7_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.r.r suffix8803 = some suffix8804 := by decide +kernel

private theorem ok_root_9_6_7_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.r.l suffix8804 = some suffix8835 := by decide +kernel

private theorem ok_root_9_6_7_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.r.r suffix8835 = some suffix8836 := by decide +kernel

private theorem ok_root_9_6_7_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.r.l suffix8836 = some suffix8869 := by decide +kernel

private theorem ok_root_9_6_7_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.r.r suffix8869 = some suffix8900 := by decide +kernel

private theorem ok_root_9_6_7_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.r.l suffix8900 = some suffix8933 := by decide +kernel

private theorem ok_root_9_6_7_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.r.r suffix8933 = some suffix8934 := by decide +kernel

private theorem ok_root_9_6_7_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_7.r.l suffix8934 = some suffix8967 := by decide +kernel

private theorem ok_root_9_6_7_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.r T5_7.r.r suffix8967 = some suffix9000 := by decide +kernel

private theorem ok_root_9_6_7_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_7.r.l suffix9000 = some suffix9001 := by decide +kernel

private theorem ok_root_9_6_7_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.l T5_7.r.r suffix9001 = some suffix9002 := by decide +kernel

private theorem ok_root_9_6_7_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_7.r.l suffix9002 = some suffix9003 := by decide +kernel

private theorem ok_root_9_6_7_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.l.r T5_7.r.r suffix9003 = some suffix9004 := by decide +kernel

private theorem ok_root_9_6_7_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_7.r.l suffix9004 = some suffix9005 := by decide +kernel

private theorem ok_root_9_6_7_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.l T5_7.r.r suffix9005 = some suffix9006 := by decide +kernel

private theorem ok_root_9_6_7_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_7.r.l suffix9006 = some suffix9007 := by decide +kernel

private theorem ok_root_9_6_7_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.l.r T5_7.r.r suffix9007 = some suffix9008 := by decide +kernel

private theorem ok_root_9_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_9.l T4_6.l T5_7.r suffix8599 = some suffix9008 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_9.l T4_6.l T5_7.r suffix8600 = some suffix9008
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8804)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8796)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8633)
            · exact ok_root_9_6_7_b17_b0
            · exact ok_root_9_6_7_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
            · exact ok_root_9_6_7_b17_b2
            · exact ok_root_9_6_7_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
            · exact ok_root_9_6_7_b17_b4
            · exact ok_root_9_6_7_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8763)
            · exact ok_root_9_6_7_b17_b6
            · exact ok_root_9_6_7_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8797)
            · exact ok_root_9_6_7_b17_b8
            · exact ok_root_9_6_7_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8799)
            · exact ok_root_9_6_7_b17_b10
            · exact ok_root_9_6_7_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8801)
            · exact ok_root_9_6_7_b17_b12
            · exact ok_root_9_6_7_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8803)
            · exact ok_root_9_6_7_b17_b14
            · exact ok_root_9_6_7_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8835)
            · exact ok_root_9_6_7_b17_b16
            · exact ok_root_9_6_7_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8869)
            · exact ok_root_9_6_7_b17_b18
            · exact ok_root_9_6_7_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
            · exact ok_root_9_6_7_b17_b20
            · exact ok_root_9_6_7_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
            · exact ok_root_9_6_7_b17_b22
            · exact ok_root_9_6_7_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_9_6_7_b17_b24
            · exact ok_root_9_6_7_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9003)
            · exact ok_root_9_6_7_b17_b26
            · exact ok_root_9_6_7_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
            · exact ok_root_9_6_7_b17_b28
            · exact ok_root_9_6_7_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9007)
            · exact ok_root_9_6_7_b17_b30
            · exact ok_root_9_6_7_b17_b31

private theorem ok_root_9_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_9.l T4_6.r T5_7.l suffix9008 = some suffix9134 := by decide +kernel

private theorem ok_root_9_6_7_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix9135 = some suffix9155 := by decide +kernel

private theorem ok_root_9_6_7_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix9155 = some suffix9156 := by decide +kernel

private theorem ok_root_9_6_7_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix9156 = some suffix9157 := by decide +kernel

private theorem ok_root_9_6_7_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix9157 = some suffix9158 := by decide +kernel

private theorem ok_root_9_6_7_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix9158 = some suffix9185 := by decide +kernel

private theorem ok_root_9_6_7_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix9185 = some suffix9186 := by decide +kernel

private theorem ok_root_9_6_7_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix9186 = some suffix9187 := by decide +kernel

private theorem ok_root_9_6_7_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix9187 = some suffix9188 := by decide +kernel

private theorem ok_root_9_6_7_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix9188 = some suffix9189 := by decide +kernel

private theorem ok_root_9_6_7_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix9189 = some suffix9190 := by decide +kernel

private theorem ok_root_9_6_7_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix9190 = some suffix9190 := by decide +kernel

private theorem ok_root_9_6_7_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix9190 = some suffix9190 := by decide +kernel

private theorem ok_root_9_6_7_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_9_6_7_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix9191 = some suffix9192 := by decide +kernel

private theorem ok_root_9_6_7_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix9192 = some suffix9192 := by decide +kernel

private theorem ok_root_9_6_7_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix9192 = some suffix9192 := by decide +kernel

private theorem ok_root_9_6_7_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix9192 = some suffix9225 := by decide +kernel

private theorem ok_root_9_6_7_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix9225 = some suffix9252 := by decide +kernel

private theorem ok_root_9_6_7_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix9252 = some suffix9268 := by decide +kernel

private theorem ok_root_9_6_7_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix9268 = some suffix9269 := by decide +kernel

private theorem ok_root_9_6_7_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix9269 = some suffix9302 := by decide +kernel

private theorem ok_root_9_6_7_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix9302 = some suffix9335 := by decide +kernel

private theorem ok_root_9_6_7_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix9335 = some suffix9360 := by decide +kernel

private theorem ok_root_9_6_7_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix9360 = some suffix9361 := by decide +kernel

private theorem ok_root_9_6_7_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix9361 = some suffix9375 := by decide +kernel

private theorem ok_root_9_6_7_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix9375 = some suffix9381 := by decide +kernel

private theorem ok_root_9_6_7_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix9381 = some suffix9382 := by decide +kernel

private theorem ok_root_9_6_7_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix9382 = some suffix9383 := by decide +kernel

private theorem ok_root_9_6_7_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix9383 = some suffix9408 := by decide +kernel

private theorem ok_root_9_6_7_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix9408 = some suffix9425 := by decide +kernel

private theorem ok_root_9_6_7_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix9425 = some suffix9426 := by decide +kernel

private theorem ok_root_9_6_7_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix9426 = some suffix9427 := by decide +kernel

private theorem ok_root_9_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_9.l T4_6.r T5_7.r suffix9134 = some suffix9427 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_6.l T3_9.l T4_6.r T5_7.r suffix9135 = some suffix9427
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_9_6_7_b19_b0
            · exact ok_root_9_6_7_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_9_6_7_b19_b2
            · exact ok_root_9_6_7_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
            · exact ok_root_9_6_7_b19_b4
            · exact ok_root_9_6_7_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_9_6_7_b19_b6
            · exact ok_root_9_6_7_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
            · exact ok_root_9_6_7_b19_b8
            · exact ok_root_9_6_7_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
            · exact ok_root_9_6_7_b19_b10
            · exact ok_root_9_6_7_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
            · exact ok_root_9_6_7_b19_b12
            · exact ok_root_9_6_7_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
            · exact ok_root_9_6_7_b19_b14
            · exact ok_root_9_6_7_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9361)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
            · exact ok_root_9_6_7_b19_b16
            · exact ok_root_9_6_7_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9268)
            · exact ok_root_9_6_7_b19_b18
            · exact ok_root_9_6_7_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9302)
            · exact ok_root_9_6_7_b19_b20
            · exact ok_root_9_6_7_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9360)
            · exact ok_root_9_6_7_b19_b22
            · exact ok_root_9_6_7_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
            · exact ok_root_9_6_7_b19_b24
            · exact ok_root_9_6_7_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
            · exact ok_root_9_6_7_b19_b26
            · exact ok_root_9_6_7_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9408)
            · exact ok_root_9_6_7_b19_b28
            · exact ok_root_9_6_7_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9426)
            · exact ok_root_9_6_7_b19_b30
            · exact ok_root_9_6_7_b19_b31

private theorem ok_root_9_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_9.r T4_6.l T5_7.l suffix9427 = some suffix9504 := by decide +kernel

private theorem ok_root_9_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_9.r T4_6.l T5_7.r suffix9504 = some suffix9676 := by decide +kernel

private theorem ok_root_9_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_9.r T4_6.r T5_7.l suffix9676 = some suffix9713 := by decide +kernel

private theorem ok_root_9_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_9.r T4_6.r T5_7.r suffix9713 = some suffix9871 := by decide +kernel

private theorem ok_root_9_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_9.l T4_6.l T5_7.l suffix9871 = some suffix9872 := by decide +kernel

private theorem ok_root_9_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_9.l T4_6.l T5_7.r suffix9872 = some suffix9873 := by decide +kernel

private theorem ok_root_9_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_9.l T4_6.r T5_7.l suffix9873 = some suffix9873 := by decide +kernel

private theorem ok_root_9_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_9.l T4_6.r T5_7.r suffix9873 = some suffix9876 := by decide +kernel

private theorem ok_root_9_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_9.r T4_6.l T5_7.l suffix9876 = some suffix9877 := by decide +kernel

private theorem ok_root_9_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_9.r T4_6.l T5_7.r suffix9877 = some suffix9878 := by decide +kernel

private theorem ok_root_9_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_9.r T4_6.r T5_7.l suffix9878 = some suffix9878 := by decide +kernel

private theorem ok_root_9_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_9.r T4_6.r T5_7.r suffix9878 = some suffix9882 := by decide +kernel

private theorem ok_root_9_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_7.v) T1_10 T2_6 T3_9 T4_6 T5_7 suffix8262 = some suffix9882 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_6 T3_9 T4_6 T5_7 suffix8263 = some suffix9882
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
            · exact ok_root_9_6_7_b0
            · exact ok_root_9_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8314)
            · exact ok_root_9_6_7_b2
            · exact ok_root_9_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8321)
            · exact ok_root_9_6_7_b4
            · exact ok_root_9_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
            · exact ok_root_9_6_7_b6
            · exact ok_root_9_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
            · exact ok_root_9_6_7_b8
            · exact ok_root_9_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_9_6_7_b10
            · exact ok_root_9_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_9_6_7_b12
            · exact ok_root_9_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_9_6_7_b14
            · exact ok_root_9_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
            · exact ok_root_9_6_7_b16
            · exact ok_root_9_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
            · exact ok_root_9_6_7_b18
            · exact ok_root_9_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9504)
            · exact ok_root_9_6_7_b20
            · exact ok_root_9_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
            · exact ok_root_9_6_7_b22
            · exact ok_root_9_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9872)
            · exact ok_root_9_6_7_b24
            · exact ok_root_9_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9873)
            · exact ok_root_9_6_7_b26
            · exact ok_root_9_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9877)
            · exact ok_root_9_6_7_b28
            · exact ok_root_9_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
            · exact ok_root_9_6_7_b30
            · exact ok_root_9_6_7_b31

private theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix9882 = some suffix9947 := by decide +kernel

private theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix9947 = some suffix9948 := by decide +kernel

private theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix9948 = some suffix9949 := by decide +kernel

private theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix9949 = some suffix9950 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix8257 = some suffix9950 := by
  have h12 : allH [] run_root_9_6 suffix9950 = some suffix9950 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

private theorem ok_root_9_7 : run_root_9 T4_7 suffix9950 = some suffix9958 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix9958 = some suffix9960 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix9960 = some suffix9962 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix9962 = some suffix9963 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix9963 = some suffix9963 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix8212 = some suffix9963 := by
  have h12 : allH [] run_root_9 suffix9963 = some suffix9963 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix9963 = some suffix10005 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix10005 = some suffix10028 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_6.v) T1_10 T2_6 L3 L4 L5 suffix0 = some suffix10028 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_6 L3 L4 L5 hs_10_6 = true := by
  rw [Replay10_06.original]
  exact Replay10_06.checked
#print axioms sub2_10_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
