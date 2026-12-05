import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_10.v).add v.v) T1_0 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add v.v) T1_0 T2_10 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix46 = some suffix48 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix48 = some suffix51 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix51 = some suffix52 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix52 = some suffix54 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix54 = some suffix59 := by decide +kernel

private noncomputable def run_root_1_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_7.v).add v.v) T1_0 T2_10 T3_1 T4_7 v

private theorem ok_root_1_7_0 : run_root_1_7 T5_0 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_7_1 : run_root_1_7 T5_1 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_7_2 : run_root_1_7 T5_2 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_7_3 : run_root_1_7 T5_3 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_7_4 : run_root_1_7 T5_4 suffix59 = some suffix60 := by decide +kernel

private theorem ok_root_1_7_5 : run_root_1_7 T5_5 suffix60 = some suffix64 := by decide +kernel

private theorem ok_root_1_7_6 : run_root_1_7 T5_6 suffix64 = some suffix250 := by decide +kernel

private theorem ok_root_1_7_7 : run_root_1_7 T5_7 suffix250 = some suffix352 := by decide +kernel

private theorem ok_root_1_7_8 : run_root_1_7 T5_8 suffix352 = some suffix353 := by decide +kernel

private theorem ok_root_1_7_9 : run_root_1_7 T5_9 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_7_10 : run_root_1_7 T5_10 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_7_11 : run_root_1_7 T5_11 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix59 = some suffix353 := by
  have h12 : allH [] run_root_1_7 suffix353 = some suffix353 := rfl
  have h11 := prepend (f := run_root_1_7) ok_root_1_7_11 h12
  have h10 := prepend (f := run_root_1_7) ok_root_1_7_10 h11
  have h9 := prepend (f := run_root_1_7) ok_root_1_7_9 h10
  have h8 := prepend (f := run_root_1_7) ok_root_1_7_8 h9
  have h7 := prepend (f := run_root_1_7) ok_root_1_7_7 h8
  have h6 := prepend (f := run_root_1_7) ok_root_1_7_6 h7
  have h5 := prepend (f := run_root_1_7) ok_root_1_7_5 h6
  have h4 := prepend (f := run_root_1_7) ok_root_1_7_4 h5
  have h3 := prepend (f := run_root_1_7) ok_root_1_7_3 h4
  have h2 := prepend (f := run_root_1_7) ok_root_1_7_2 h3
  have h1 := prepend (f := run_root_1_7) ok_root_1_7_1 h2
  have h0 := prepend (f := run_root_1_7) ok_root_1_7_0 h1
  exact h0

private noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_8.v).add v.v) T1_0 T2_10 T3_1 T4_8 v

private theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix353 = some suffix353 := by decide +kernel

private theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix353 = some suffix356 := by decide +kernel

private theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.l suffix357 = some suffix358 := by decide +kernel

private theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_6.r suffix358 = some suffix479 := by decide +kernel

private theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.l suffix479 = some suffix480 := by decide +kernel

private theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_6.r suffix480 = some suffix481 := by decide +kernel

private theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.l suffix481 = some suffix482 := by decide +kernel

private theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_6.r suffix482 = some suffix617 := by decide +kernel

private theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.l suffix617 = some suffix617 := by decide +kernel

private theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_6.r suffix617 = some suffix624 := by decide +kernel

private theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.l suffix624 = some suffix625 := by decide +kernel

private theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_6.r suffix625 = some suffix634 := by decide +kernel

private theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.l suffix634 = some suffix634 := by decide +kernel

private theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_6.r suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.l suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_6.r suffix636 = some suffix642 := by decide +kernel

private theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.l suffix642 = some suffix642 := by decide +kernel

private theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_6.r suffix642 = some suffix643 := by decide +kernel

private theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.l suffix643 = some suffix660 := by decide +kernel

private theorem ok_root_1_8_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_1_8_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_1_8_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_1_8_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r suffix664 = some suffix665 := by decide +kernel

private theorem ok_root_1_8_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_1_8_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r suffix666 = some suffix699 := by decide +kernel

private theorem ok_root_1_8_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l suffix699 = some suffix700 := by decide +kernel

private theorem ok_root_1_8_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r suffix700 = some suffix733 := by decide +kernel

private theorem ok_root_1_8_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l suffix733 = some suffix734 := by decide +kernel

private theorem ok_root_1_8_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r suffix734 = some suffix735 := by decide +kernel

private theorem ok_root_1_8_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_1_8_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r suffix736 = some suffix737 := by decide +kernel

private theorem ok_root_1_8_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l suffix737 = some suffix770 := by decide +kernel

private theorem ok_root_1_8_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r suffix770 = some suffix803 := by decide +kernel

private theorem ok_root_1_8_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l suffix803 = some suffix835 := by decide +kernel

private theorem ok_root_1_8_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r suffix835 = some suffix868 := by decide +kernel

private theorem ok_root_1_8_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.l suffix868 = some suffix869 := by decide +kernel

private theorem ok_root_1_8_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_6.r.r suffix869 = some suffix870 := by decide +kernel

private theorem ok_root_1_8_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.l suffix870 = some suffix871 := by decide +kernel

private theorem ok_root_1_8_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_6.r.r suffix871 = some suffix872 := by decide +kernel

private theorem ok_root_1_8_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.l suffix872 = some suffix873 := by decide +kernel

private theorem ok_root_1_8_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_6.r.r suffix873 = some suffix906 := by decide +kernel

private theorem ok_root_1_8_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.l suffix906 = some suffix938 := by decide +kernel

private theorem ok_root_1_8_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_6.r.r suffix938 = some suffix971 := by decide +kernel

private theorem ok_root_1_8_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.l suffix971 = some suffix972 := by decide +kernel

private theorem ok_root_1_8_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_6.r.r suffix972 = some suffix973 := by decide +kernel

private theorem ok_root_1_8_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.l suffix973 = some suffix974 := by decide +kernel

private theorem ok_root_1_8_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_6.r.r suffix974 = some suffix975 := by decide +kernel

private theorem ok_root_1_8_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.l suffix975 = some suffix999 := by decide +kernel

private theorem ok_root_1_8_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_6.r.r suffix999 = some suffix1032 := by decide +kernel

private theorem ok_root_1_8_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.l suffix1032 = some suffix1065 := by decide +kernel

private theorem ok_root_1_8_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_6.r.r suffix1065 = some suffix1098 := by decide +kernel

private theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.r suffix660 = some suffix1098 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.l T4_8.l T5_6.r suffix661 = some suffix1098
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_1_8_6_b17_b0
            · exact ok_root_1_8_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_1_8_6_b17_b2
            · exact ok_root_1_8_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_1_8_6_b17_b4
            · exact ok_root_1_8_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
            · exact ok_root_1_8_6_b17_b6
            · exact ok_root_1_8_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
            · exact ok_root_1_8_6_b17_b8
            · exact ok_root_1_8_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_1_8_6_b17_b10
            · exact ok_root_1_8_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
            · exact ok_root_1_8_6_b17_b12
            · exact ok_root_1_8_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_1_8_6_b17_b14
            · exact ok_root_1_8_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
            · exact ok_root_1_8_6_b17_b16
            · exact ok_root_1_8_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_1_8_6_b17_b18
            · exact ok_root_1_8_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_1_8_6_b17_b20
            · exact ok_root_1_8_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
            · exact ok_root_1_8_6_b17_b22
            · exact ok_root_1_8_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
            · exact ok_root_1_8_6_b17_b24
            · exact ok_root_1_8_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
            · exact ok_root_1_8_6_b17_b26
            · exact ok_root_1_8_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_1_8_6_b17_b28
            · exact ok_root_1_8_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_1_8_6_b17_b30
            · exact ok_root_1_8_6_b17_b31

private theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.l suffix1098 = some suffix1099 := by decide +kernel

private theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_6.r suffix1099 = some suffix1225 := by decide +kernel

private theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_6.l suffix1225 = some suffix1232 := by decide +kernel

private theorem ok_root_1_8_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.l suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_1_8_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.r suffix1234 = some suffix1267 := by decide +kernel

private theorem ok_root_1_8_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_6.r.l suffix1267 = some suffix1268 := by decide +kernel

private theorem ok_root_1_8_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_6.r.r suffix1268 = some suffix1301 := by decide +kernel

private theorem ok_root_1_8_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_6.r.l suffix1301 = some suffix1302 := by decide +kernel

private theorem ok_root_1_8_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_6.r.r suffix1302 = some suffix1321 := by decide +kernel

private theorem ok_root_1_8_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_6.r.l suffix1321 = some suffix1322 := by decide +kernel

private theorem ok_root_1_8_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_6.r.r suffix1322 = some suffix1346 := by decide +kernel

private theorem ok_root_1_8_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_6.r.l suffix1346 = some suffix1347 := by decide +kernel

private theorem ok_root_1_8_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_6.r.r suffix1347 = some suffix1380 := by decide +kernel

private theorem ok_root_1_8_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_6.r.l suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_1_8_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_6.r.r suffix1381 = some suffix1414 := by decide +kernel

private theorem ok_root_1_8_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_6.r.l suffix1414 = some suffix1415 := by decide +kernel

private theorem ok_root_1_8_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_6.r.r suffix1415 = some suffix1426 := by decide +kernel

private theorem ok_root_1_8_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_6.r.l suffix1426 = some suffix1427 := by decide +kernel

private theorem ok_root_1_8_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_6.r.r suffix1427 = some suffix1450 := by decide +kernel

private theorem ok_root_1_8_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.l suffix1450 = some suffix1451 := by decide +kernel

private theorem ok_root_1_8_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_6.r.r suffix1451 = some suffix1476 := by decide +kernel

private theorem ok_root_1_8_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_6.r.l suffix1476 = some suffix1477 := by decide +kernel

private theorem ok_root_1_8_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_6.r.r suffix1477 = some suffix1510 := by decide +kernel

private theorem ok_root_1_8_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_6.r.l suffix1510 = some suffix1510 := by decide +kernel

private theorem ok_root_1_8_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_6.r.r suffix1510 = some suffix1511 := by decide +kernel

private theorem ok_root_1_8_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_6.r.l suffix1511 = some suffix1512 := by decide +kernel

private theorem ok_root_1_8_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_6.r.r suffix1512 = some suffix1534 := by decide +kernel

private theorem ok_root_1_8_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_6.r.l suffix1534 = some suffix1545 := by decide +kernel

private theorem ok_root_1_8_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_6.r.r suffix1545 = some suffix1576 := by decide +kernel

private theorem ok_root_1_8_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_6.r.l suffix1576 = some suffix1600 := by decide +kernel

private theorem ok_root_1_8_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_6.r.r suffix1600 = some suffix1633 := by decide +kernel

private theorem ok_root_1_8_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_6.r.l suffix1633 = some suffix1634 := by decide +kernel

private theorem ok_root_1_8_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_6.r.r suffix1634 = some suffix1635 := by decide +kernel

private theorem ok_root_1_8_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_6.r.l suffix1635 = some suffix1636 := by decide +kernel

private theorem ok_root_1_8_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_6.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_6.r.r suffix1636 = some suffix1661 := by decide +kernel

private theorem ok_root_1_8_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_6.r suffix1232 = some suffix1661 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.l T5_6.r suffix1233 = some suffix1661
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
            · exact ok_root_1_8_6_b21_b0
            · exact ok_root_1_8_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
            · exact ok_root_1_8_6_b21_b2
            · exact ok_root_1_8_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_1_8_6_b21_b4
            · exact ok_root_1_8_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
            · exact ok_root_1_8_6_b21_b6
            · exact ok_root_1_8_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_1_8_6_b21_b8
            · exact ok_root_1_8_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_1_8_6_b21_b10
            · exact ok_root_1_8_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_1_8_6_b21_b12
            · exact ok_root_1_8_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_1_8_6_b21_b14
            · exact ok_root_1_8_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1534)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_1_8_6_b21_b16
            · exact ok_root_1_8_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1477)
            · exact ok_root_1_8_6_b21_b18
            · exact ok_root_1_8_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
            · exact ok_root_1_8_6_b21_b20
            · exact ok_root_1_8_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1512)
            · exact ok_root_1_8_6_b21_b22
            · exact ok_root_1_8_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
            · exact ok_root_1_8_6_b21_b24
            · exact ok_root_1_8_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_1_8_6_b21_b26
            · exact ok_root_1_8_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1634)
            · exact ok_root_1_8_6_b21_b28
            · exact ok_root_1_8_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1636)
            · exact ok_root_1_8_6_b21_b30
            · exact ok_root_1_8_6_b21_b31

private theorem ok_root_1_8_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.l T3_1.r T4_8.r T5_6.l suffix1661 = some suffix1662 := by decide +kernel

private theorem ok_root_1_8_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.l T3_1.r T4_8.r T5_6.r suffix1662 = some suffix1842 := by decide +kernel

private theorem ok_root_1_8_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.r T3_1.l T4_8.l T5_6.l suffix1842 = some suffix1849 := by decide +kernel

private theorem ok_root_1_8_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_10.r T3_1.l T4_8.l T5_6.r suffix1849 = some suffix1985 := by decide +kernel

private theorem ok_root_1_8_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.r T3_1.l T4_8.r T5_6.l suffix1985 = some suffix1986 := by decide +kernel

private theorem ok_root_1_8_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.r T3_1.l T4_8.r T5_6.r suffix1986 = some suffix2035 := by decide +kernel

private theorem ok_root_1_8_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_0.r T2_10.r T3_1.r T4_8.l T5_6.l suffix2035 = some suffix2036 := by decide +kernel

private theorem ok_root_1_8_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_0.r T2_10.r T3_1.r T4_8.l T5_6.r suffix2036 = some suffix2145 := by decide +kernel

private theorem ok_root_1_8_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_0.r T2_10.r T3_1.r T4_8.r T5_6.l suffix2145 = some suffix2146 := by decide +kernel

private theorem ok_root_1_8_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_0.r T2_10.r T3_1.r T4_8.r T5_6.r suffix2146 = some suffix2214 := by decide +kernel

private theorem ok_root_1_8_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_6.v) T1_0 T2_10 T3_1 T4_8 T5_6 suffix356 = some suffix2214 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_1 T4_8 T5_6 suffix357 = some suffix2214
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_1_8_6_b0
            · exact ok_root_1_8_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix480)
            · exact ok_root_1_8_6_b2
            · exact ok_root_1_8_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix482)
            · exact ok_root_1_8_6_b4
            · exact ok_root_1_8_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_1_8_6_b6
            · exact ok_root_1_8_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_1_8_6_b8
            · exact ok_root_1_8_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_1_8_6_b10
            · exact ok_root_1_8_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_1_8_6_b12
            · exact ok_root_1_8_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_1_8_6_b14
            · exact ok_root_1_8_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_1_8_6_b16
            · exact ok_root_1_8_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
            · exact ok_root_1_8_6_b18
            · exact ok_root_1_8_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
            · exact ok_root_1_8_6_b20
            · exact ok_root_1_8_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_1_8_6_b22
            · exact ok_root_1_8_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2035)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_1_8_6_b24
            · exact ok_root_1_8_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_1_8_6_b26
            · exact ok_root_1_8_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
            · exact ok_root_1_8_6_b28
            · exact ok_root_1_8_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2146)
            · exact ok_root_1_8_6_b30
            · exact ok_root_1_8_6_b31

private theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_7.l suffix2215 = some suffix2347 := by decide +kernel

private theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_10.l T3_1.l T4_8.l T5_7.r suffix2347 = some suffix2350 := by decide +kernel

private theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_7.l suffix2350 = some suffix2357 := by decide +kernel

private theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_10.l T3_1.l T4_8.r T5_7.r suffix2357 = some suffix2358 := by decide +kernel

private theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_7.l suffix2358 = some suffix2591 := by decide +kernel

private theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_10.l T3_1.r T4_8.l T5_7.r suffix2591 = some suffix2598 := by decide +kernel

private theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_7.l suffix2598 = some suffix2607 := by decide +kernel

private theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_10.l T3_1.r T4_8.r T5_7.r suffix2607 = some suffix2608 := by decide +kernel

private theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_7.l suffix2608 = some suffix2611 := by decide +kernel

private theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_10.r T3_1.l T4_8.l T5_7.r suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_7.l suffix2611 = some suffix2612 := by decide +kernel

private theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_10.r T3_1.l T4_8.r T5_7.r suffix2612 = some suffix2612 := by decide +kernel

private theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_7.l suffix2612 = some suffix2625 := by decide +kernel

private theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.l T2_10.r T3_1.r T4_8.l T5_7.r suffix2625 = some suffix2626 := by decide +kernel

private theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_7.l suffix2626 = some suffix2631 := by decide +kernel

private theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.l T2_10.r T3_1.r T4_8.r T5_7.r suffix2631 = some suffix2632 := by decide +kernel

private theorem ok_root_1_8_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_7.l.l suffix2633 = some suffix2634 := by decide +kernel

private theorem ok_root_1_8_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.l T5_7.l.r suffix2634 = some suffix2635 := by decide +kernel

private theorem ok_root_1_8_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_7.l.l suffix2635 = some suffix2636 := by decide +kernel

private theorem ok_root_1_8_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.l.r T5_7.l.r suffix2636 = some suffix2637 := by decide +kernel

private theorem ok_root_1_8_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_7.l.l suffix2637 = some suffix2670 := by decide +kernel

private theorem ok_root_1_8_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.l T5_7.l.r suffix2670 = some suffix2700 := by decide +kernel

private theorem ok_root_1_8_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_7.l.l suffix2700 = some suffix2733 := by decide +kernel

private theorem ok_root_1_8_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.l.r T5_7.l.r suffix2733 = some suffix2766 := by decide +kernel

private theorem ok_root_1_8_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_7.l.l suffix2766 = some suffix2767 := by decide +kernel

private theorem ok_root_1_8_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.l T5_7.l.r suffix2767 = some suffix2768 := by decide +kernel

private theorem ok_root_1_8_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_7.l.l suffix2768 = some suffix2769 := by decide +kernel

private theorem ok_root_1_8_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.l.r T5_7.l.r suffix2769 = some suffix2770 := by decide +kernel

private theorem ok_root_1_8_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_7.l.l suffix2770 = some suffix2802 := by decide +kernel

private theorem ok_root_1_8_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.l T5_7.l.r suffix2802 = some suffix2819 := by decide +kernel

private theorem ok_root_1_8_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_7.l.l suffix2819 = some suffix2852 := by decide +kernel

private theorem ok_root_1_8_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.l.r T5_7.l.r suffix2852 = some suffix2882 := by decide +kernel

private theorem ok_root_1_8_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_7.l.l suffix2882 = some suffix2883 := by decide +kernel

private theorem ok_root_1_8_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.l T5_7.l.r suffix2883 = some suffix2884 := by decide +kernel

private theorem ok_root_1_8_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_7.l.l suffix2884 = some suffix2885 := by decide +kernel

private theorem ok_root_1_8_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.l.r T5_7.l.r suffix2885 = some suffix2886 := by decide +kernel

private theorem ok_root_1_8_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_7.l.l suffix2886 = some suffix2919 := by decide +kernel

private theorem ok_root_1_8_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.l T5_7.l.r suffix2919 = some suffix2952 := by decide +kernel

private theorem ok_root_1_8_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_7.l.l suffix2952 = some suffix2985 := by decide +kernel

private theorem ok_root_1_8_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.l.r T5_7.l.r suffix2985 = some suffix3018 := by decide +kernel

private theorem ok_root_1_8_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_7.l.l suffix3018 = some suffix3019 := by decide +kernel

private theorem ok_root_1_8_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.l T5_7.l.r suffix3019 = some suffix3020 := by decide +kernel

private theorem ok_root_1_8_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_7.l.l suffix3020 = some suffix3021 := by decide +kernel

private theorem ok_root_1_8_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.l.r T5_7.l.r suffix3021 = some suffix3022 := by decide +kernel

private theorem ok_root_1_8_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_7.l.l suffix3022 = some suffix3055 := by decide +kernel

private theorem ok_root_1_8_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.l T5_7.l.r suffix3055 = some suffix3081 := by decide +kernel

private theorem ok_root_1_8_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_7.l.l suffix3081 = some suffix3114 := by decide +kernel

private theorem ok_root_1_8_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.l.r T5_7.l.r suffix3114 = some suffix3147 := by decide +kernel

private theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_7.l suffix2632 = some suffix3147 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.l T4_8.l T5_7.l suffix2633 = some suffix3147
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_1_8_7_b16_b0
            · exact ok_root_1_8_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
            · exact ok_root_1_8_7_b16_b2
            · exact ok_root_1_8_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
            · exact ok_root_1_8_7_b16_b4
            · exact ok_root_1_8_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
            · exact ok_root_1_8_7_b16_b6
            · exact ok_root_1_8_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_1_8_7_b16_b8
            · exact ok_root_1_8_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
            · exact ok_root_1_8_7_b16_b10
            · exact ok_root_1_8_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_1_8_7_b16_b12
            · exact ok_root_1_8_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
            · exact ok_root_1_8_7_b16_b14
            · exact ok_root_1_8_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_1_8_7_b16_b16
            · exact ok_root_1_8_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_1_8_7_b16_b18
            · exact ok_root_1_8_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_1_8_7_b16_b20
            · exact ok_root_1_8_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_1_8_7_b16_b22
            · exact ok_root_1_8_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
            · exact ok_root_1_8_7_b16_b24
            · exact ok_root_1_8_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_1_8_7_b16_b26
            · exact ok_root_1_8_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_1_8_7_b16_b28
            · exact ok_root_1_8_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3114)
            · exact ok_root_1_8_7_b16_b30
            · exact ok_root_1_8_7_b16_b31

private theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_10.l T3_1.l T4_8.l T5_7.r suffix3147 = some suffix3267 := by decide +kernel

private theorem ok_root_1_8_7_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix3268 = some suffix3269 := by decide +kernel

private theorem ok_root_1_8_7_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_1_8_7_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix3270 = some suffix3271 := by decide +kernel

private theorem ok_root_1_8_7_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix3271 = some suffix3271 := by decide +kernel

private theorem ok_root_1_8_7_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix3271 = some suffix3304 := by decide +kernel

private theorem ok_root_1_8_7_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix3304 = some suffix3335 := by decide +kernel

private theorem ok_root_1_8_7_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix3335 = some suffix3336 := by decide +kernel

private theorem ok_root_1_8_7_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix3336 = some suffix3337 := by decide +kernel

private theorem ok_root_1_8_7_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix3337 = some suffix3338 := by decide +kernel

private theorem ok_root_1_8_7_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix3338 = some suffix3339 := by decide +kernel

private theorem ok_root_1_8_7_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix3339 = some suffix3340 := by decide +kernel

private theorem ok_root_1_8_7_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix3340 = some suffix3340 := by decide +kernel

private theorem ok_root_1_8_7_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix3340 = some suffix3373 := by decide +kernel

private theorem ok_root_1_8_7_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix3373 = some suffix3401 := by decide +kernel

private theorem ok_root_1_8_7_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix3401 = some suffix3402 := by decide +kernel

private theorem ok_root_1_8_7_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix3402 = some suffix3403 := by decide +kernel

private theorem ok_root_1_8_7_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix3403 = some suffix3404 := by decide +kernel

private theorem ok_root_1_8_7_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix3404 = some suffix3405 := by decide +kernel

private theorem ok_root_1_8_7_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix3405 = some suffix3406 := by decide +kernel

private theorem ok_root_1_8_7_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix3406 = some suffix3407 := by decide +kernel

private theorem ok_root_1_8_7_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix3407 = some suffix3440 := by decide +kernel

private theorem ok_root_1_8_7_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix3440 = some suffix3473 := by decide +kernel

private theorem ok_root_1_8_7_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix3473 = some suffix3504 := by decide +kernel

private theorem ok_root_1_8_7_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix3504 = some suffix3534 := by decide +kernel

private theorem ok_root_1_8_7_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_1_8_7_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_1_8_7_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix3536 = some suffix3537 := by decide +kernel

private theorem ok_root_1_8_7_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix3537 = some suffix3538 := by decide +kernel

private theorem ok_root_1_8_7_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix3538 = some suffix3571 := by decide +kernel

private theorem ok_root_1_8_7_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix3571 = some suffix3604 := by decide +kernel

private theorem ok_root_1_8_7_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix3604 = some suffix3637 := by decide +kernel

private theorem ok_root_1_8_7_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix3637 = some suffix3668 := by decide +kernel

private theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_7.l suffix3267 = some suffix3668 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.l T4_8.r T5_7.l suffix3268 = some suffix3668
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_1_8_7_b18_b0
            · exact ok_root_1_8_7_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_1_8_7_b18_b2
            · exact ok_root_1_8_7_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_1_8_7_b18_b4
            · exact ok_root_1_8_7_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
            · exact ok_root_1_8_7_b18_b6
            · exact ok_root_1_8_7_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_1_8_7_b18_b8
            · exact ok_root_1_8_7_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_1_8_7_b18_b10
            · exact ok_root_1_8_7_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_1_8_7_b18_b12
            · exact ok_root_1_8_7_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_1_8_7_b18_b14
            · exact ok_root_1_8_7_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
            · exact ok_root_1_8_7_b18_b16
            · exact ok_root_1_8_7_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
            · exact ok_root_1_8_7_b18_b18
            · exact ok_root_1_8_7_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_1_8_7_b18_b20
            · exact ok_root_1_8_7_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
            · exact ok_root_1_8_7_b18_b22
            · exact ok_root_1_8_7_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_1_8_7_b18_b24
            · exact ok_root_1_8_7_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
            · exact ok_root_1_8_7_b18_b26
            · exact ok_root_1_8_7_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3571)
            · exact ok_root_1_8_7_b18_b28
            · exact ok_root_1_8_7_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
            · exact ok_root_1_8_7_b18_b30
            · exact ok_root_1_8_7_b18_b31

private theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_10.l T3_1.l T4_8.r T5_7.r suffix3668 = some suffix3782 := by decide +kernel

private theorem ok_root_1_8_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix3783 = some suffix3816 := by decide +kernel

private theorem ok_root_1_8_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix3816 = some suffix3849 := by decide +kernel

private theorem ok_root_1_8_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix3849 = some suffix3882 := by decide +kernel

private theorem ok_root_1_8_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix3882 = some suffix3915 := by decide +kernel

private theorem ok_root_1_8_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix3915 = some suffix3943 := by decide +kernel

private theorem ok_root_1_8_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix3943 = some suffix3970 := by decide +kernel

private theorem ok_root_1_8_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix3970 = some suffix4003 := by decide +kernel

private theorem ok_root_1_8_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix4003 = some suffix4036 := by decide +kernel

private theorem ok_root_1_8_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix4036 = some suffix4069 := by decide +kernel

private theorem ok_root_1_8_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix4069 = some suffix4095 := by decide +kernel

private theorem ok_root_1_8_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix4095 = some suffix4128 := by decide +kernel

private theorem ok_root_1_8_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix4128 = some suffix4161 := by decide +kernel

private theorem ok_root_1_8_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix4161 = some suffix4180 := by decide +kernel

private theorem ok_root_1_8_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix4180 = some suffix4188 := by decide +kernel

private theorem ok_root_1_8_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix4188 = some suffix4221 := by decide +kernel

private theorem ok_root_1_8_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix4221 = some suffix4251 := by decide +kernel

private theorem ok_root_1_8_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.l suffix4251 = some suffix4284 := by decide +kernel

private theorem ok_root_1_8_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.l.r suffix4284 = some suffix4317 := by decide +kernel

private theorem ok_root_1_8_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.l suffix4317 = some suffix4350 := by decide +kernel

private theorem ok_root_1_8_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.l.r suffix4350 = some suffix4383 := by decide +kernel

private theorem ok_root_1_8_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.l suffix4383 = some suffix4384 := by decide +kernel

private theorem ok_root_1_8_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.l.r suffix4384 = some suffix4410 := by decide +kernel

private theorem ok_root_1_8_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.l suffix4410 = some suffix4443 := by decide +kernel

private theorem ok_root_1_8_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.l.r suffix4443 = some suffix4476 := by decide +kernel

private theorem ok_root_1_8_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.l suffix4476 = some suffix4509 := by decide +kernel

private theorem ok_root_1_8_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.l.r suffix4509 = some suffix4538 := by decide +kernel

private theorem ok_root_1_8_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.l suffix4538 = some suffix4571 := by decide +kernel

private theorem ok_root_1_8_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.l.r suffix4571 = some suffix4604 := by decide +kernel

private theorem ok_root_1_8_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.l suffix4604 = some suffix4605 := by decide +kernel

private theorem ok_root_1_8_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.l.r suffix4605 = some suffix4622 := by decide +kernel

private theorem ok_root_1_8_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.l suffix4622 = some suffix4655 := by decide +kernel

private theorem ok_root_1_8_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.l.r suffix4655 = some suffix4688 := by decide +kernel

private theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.l suffix3782 = some suffix4688 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.l suffix3783 = some suffix4688
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
            · exact ok_root_1_8_7_b20_b0
            · exact ok_root_1_8_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
            · exact ok_root_1_8_7_b20_b2
            · exact ok_root_1_8_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
            · exact ok_root_1_8_7_b20_b4
            · exact ok_root_1_8_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
            · exact ok_root_1_8_7_b20_b6
            · exact ok_root_1_8_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
            · exact ok_root_1_8_7_b20_b8
            · exact ok_root_1_8_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_1_8_7_b20_b10
            · exact ok_root_1_8_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_1_8_7_b20_b12
            · exact ok_root_1_8_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
            · exact ok_root_1_8_7_b20_b14
            · exact ok_root_1_8_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
            · exact ok_root_1_8_7_b20_b16
            · exact ok_root_1_8_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_1_8_7_b20_b18
            · exact ok_root_1_8_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4384)
            · exact ok_root_1_8_7_b20_b20
            · exact ok_root_1_8_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
            · exact ok_root_1_8_7_b20_b22
            · exact ok_root_1_8_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
            · exact ok_root_1_8_7_b20_b24
            · exact ok_root_1_8_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
            · exact ok_root_1_8_7_b20_b26
            · exact ok_root_1_8_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_1_8_7_b20_b28
            · exact ok_root_1_8_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
            · exact ok_root_1_8_7_b20_b30
            · exact ok_root_1_8_7_b20_b31

private theorem ok_root_1_8_7_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l suffix4689 = some suffix4708 := by decide +kernel

private theorem ok_root_1_8_7_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r suffix4708 = some suffix4709 := by decide +kernel

private theorem ok_root_1_8_7_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l suffix4709 = some suffix4734 := by decide +kernel

private theorem ok_root_1_8_7_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r suffix4734 = some suffix4735 := by decide +kernel

private theorem ok_root_1_8_7_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l suffix4735 = some suffix4736 := by decide +kernel

private theorem ok_root_1_8_7_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r suffix4736 = some suffix4736 := by decide +kernel

private theorem ok_root_1_8_7_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l suffix4736 = some suffix4757 := by decide +kernel

private theorem ok_root_1_8_7_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r suffix4757 = some suffix4758 := by decide +kernel

private theorem ok_root_1_8_7_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l suffix4758 = some suffix4759 := by decide +kernel

private theorem ok_root_1_8_7_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r suffix4759 = some suffix4759 := by decide +kernel

private theorem ok_root_1_8_7_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l suffix4759 = some suffix4780 := by decide +kernel

private theorem ok_root_1_8_7_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r suffix4780 = some suffix4781 := by decide +kernel

private theorem ok_root_1_8_7_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l suffix4781 = some suffix4782 := by decide +kernel

private theorem ok_root_1_8_7_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r suffix4782 = some suffix4782 := by decide +kernel

private theorem ok_root_1_8_7_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l suffix4782 = some suffix4797 := by decide +kernel

private theorem ok_root_1_8_7_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r suffix4797 = some suffix4798 := by decide +kernel

private theorem ok_root_1_8_7_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.l suffix4798 = some suffix4823 := by decide +kernel

private theorem ok_root_1_8_7_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.l T5_7.r.r suffix4823 = some suffix4824 := by decide +kernel

private theorem ok_root_1_8_7_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.l suffix4824 = some suffix4857 := by decide +kernel

private theorem ok_root_1_8_7_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.l.r T5_7.r.r suffix4857 = some suffix4858 := by decide +kernel

private theorem ok_root_1_8_7_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.l suffix4858 = some suffix4859 := by decide +kernel

private theorem ok_root_1_8_7_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.l T5_7.r.r suffix4859 = some suffix4860 := by decide +kernel

private theorem ok_root_1_8_7_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.l suffix4860 = some suffix4893 := by decide +kernel

private theorem ok_root_1_8_7_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.l.r T5_7.r.r suffix4893 = some suffix4894 := by decide +kernel

private theorem ok_root_1_8_7_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.l suffix4894 = some suffix4895 := by decide +kernel

private theorem ok_root_1_8_7_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.l T5_7.r.r suffix4895 = some suffix4895 := by decide +kernel

private theorem ok_root_1_8_7_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.l suffix4895 = some suffix4928 := by decide +kernel

private theorem ok_root_1_8_7_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.l.r T5_7.r.r suffix4928 = some suffix4929 := by decide +kernel

private theorem ok_root_1_8_7_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.l suffix4929 = some suffix4930 := by decide +kernel

private theorem ok_root_1_8_7_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.l T5_7.r.r suffix4930 = some suffix4930 := by decide +kernel

private theorem ok_root_1_8_7_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.l suffix4930 = some suffix4962 := by decide +kernel

private theorem ok_root_1_8_7_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.l.r T5_7.r.r suffix4962 = some suffix4963 := by decide +kernel

private theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.r suffix4688 = some suffix4963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.l T5_7.r suffix4689 = some suffix4963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4798)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_1_8_7_b21_b0
            · exact ok_root_1_8_7_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4734)
            · exact ok_root_1_8_7_b21_b2
            · exact ok_root_1_8_7_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
            · exact ok_root_1_8_7_b21_b4
            · exact ok_root_1_8_7_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4757)
            · exact ok_root_1_8_7_b21_b6
            · exact ok_root_1_8_7_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
            · exact ok_root_1_8_7_b21_b8
            · exact ok_root_1_8_7_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
            · exact ok_root_1_8_7_b21_b10
            · exact ok_root_1_8_7_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
            · exact ok_root_1_8_7_b21_b12
            · exact ok_root_1_8_7_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
            · exact ok_root_1_8_7_b21_b14
            · exact ok_root_1_8_7_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_1_8_7_b21_b16
            · exact ok_root_1_8_7_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
            · exact ok_root_1_8_7_b21_b18
            · exact ok_root_1_8_7_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4859)
            · exact ok_root_1_8_7_b21_b20
            · exact ok_root_1_8_7_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4893)
            · exact ok_root_1_8_7_b21_b22
            · exact ok_root_1_8_7_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4895)
            · exact ok_root_1_8_7_b21_b24
            · exact ok_root_1_8_7_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
            · exact ok_root_1_8_7_b21_b26
            · exact ok_root_1_8_7_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
            · exact ok_root_1_8_7_b21_b28
            · exact ok_root_1_8_7_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
            · exact ok_root_1_8_7_b21_b30
            · exact ok_root_1_8_7_b21_b31

private theorem ok_root_1_8_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix4964 = some suffix4997 := by decide +kernel

private theorem ok_root_1_8_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix4997 = some suffix5030 := by decide +kernel

private theorem ok_root_1_8_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix5030 = some suffix5031 := by decide +kernel

private theorem ok_root_1_8_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix5031 = some suffix5032 := by decide +kernel

private theorem ok_root_1_8_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix5032 = some suffix5033 := by decide +kernel

private theorem ok_root_1_8_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix5033 = some suffix5061 := by decide +kernel

private theorem ok_root_1_8_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_1_8_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_1_8_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix5063 = some suffix5096 := by decide +kernel

private theorem ok_root_1_8_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix5096 = some suffix5129 := by decide +kernel

private theorem ok_root_1_8_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix5129 = some suffix5130 := by decide +kernel

private theorem ok_root_1_8_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix5130 = some suffix5131 := by decide +kernel

private theorem ok_root_1_8_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix5131 = some suffix5132 := by decide +kernel

private theorem ok_root_1_8_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix5132 = some suffix5162 := by decide +kernel

private theorem ok_root_1_8_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_1_8_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix5163 = some suffix5164 := by decide +kernel

private theorem ok_root_1_8_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.l suffix5164 = some suffix5197 := by decide +kernel

private theorem ok_root_1_8_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.l.r suffix5197 = some suffix5230 := by decide +kernel

private theorem ok_root_1_8_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.l suffix5230 = some suffix5262 := by decide +kernel

private theorem ok_root_1_8_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.l.r suffix5262 = some suffix5295 := by decide +kernel

private theorem ok_root_1_8_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.l suffix5295 = some suffix5328 := by decide +kernel

private theorem ok_root_1_8_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.l.r suffix5328 = some suffix5361 := by decide +kernel

private theorem ok_root_1_8_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.l suffix5361 = some suffix5362 := by decide +kernel

private theorem ok_root_1_8_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.l.r suffix5362 = some suffix5363 := by decide +kernel

private theorem ok_root_1_8_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.l suffix5363 = some suffix5396 := by decide +kernel

private theorem ok_root_1_8_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.l.r suffix5396 = some suffix5429 := by decide +kernel

private theorem ok_root_1_8_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.l suffix5429 = some suffix5462 := by decide +kernel

private theorem ok_root_1_8_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.l.r suffix5462 = some suffix5495 := by decide +kernel

private theorem ok_root_1_8_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.l suffix5495 = some suffix5528 := by decide +kernel

private theorem ok_root_1_8_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.l.r suffix5528 = some suffix5561 := by decide +kernel

private theorem ok_root_1_8_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.l suffix5561 = some suffix5562 := by decide +kernel

private theorem ok_root_1_8_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.l.r suffix5562 = some suffix5563 := by decide +kernel

private theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_10.l T3_1.r T4_8.r T5_7.l suffix4963 = some suffix5563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.r T5_7.l suffix4964 = some suffix5563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5164)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4997)
            · exact ok_root_1_8_7_b22_b0
            · exact ok_root_1_8_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5031)
            · exact ok_root_1_8_7_b22_b2
            · exact ok_root_1_8_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5033)
            · exact ok_root_1_8_7_b22_b4
            · exact ok_root_1_8_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_1_8_7_b22_b6
            · exact ok_root_1_8_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
            · exact ok_root_1_8_7_b22_b8
            · exact ok_root_1_8_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5130)
            · exact ok_root_1_8_7_b22_b10
            · exact ok_root_1_8_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5132)
            · exact ok_root_1_8_7_b22_b12
            · exact ok_root_1_8_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_1_8_7_b22_b14
            · exact ok_root_1_8_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
            · exact ok_root_1_8_7_b22_b16
            · exact ok_root_1_8_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
            · exact ok_root_1_8_7_b22_b18
            · exact ok_root_1_8_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
            · exact ok_root_1_8_7_b22_b20
            · exact ok_root_1_8_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5362)
            · exact ok_root_1_8_7_b22_b22
            · exact ok_root_1_8_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_1_8_7_b22_b24
            · exact ok_root_1_8_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
            · exact ok_root_1_8_7_b22_b26
            · exact ok_root_1_8_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5528)
            · exact ok_root_1_8_7_b22_b28
            · exact ok_root_1_8_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5562)
            · exact ok_root_1_8_7_b22_b30
            · exact ok_root_1_8_7_b22_b31

private theorem ok_root_1_8_7_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix5564 = some suffix5584 := by decide +kernel

private theorem ok_root_1_8_7_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix5584 = some suffix5585 := by decide +kernel

private theorem ok_root_1_8_7_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix5585 = some suffix5586 := by decide +kernel

private theorem ok_root_1_8_7_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix5586 = some suffix5586 := by decide +kernel

private theorem ok_root_1_8_7_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix5586 = some suffix5587 := by decide +kernel

private theorem ok_root_1_8_7_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix5587 = some suffix5588 := by decide +kernel

private theorem ok_root_1_8_7_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l suffix5588 = some suffix5589 := by decide +kernel

private theorem ok_root_1_8_7_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r suffix5589 = some suffix5589 := by decide +kernel

private theorem ok_root_1_8_7_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l suffix5589 = some suffix5608 := by decide +kernel

private theorem ok_root_1_8_7_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r suffix5608 = some suffix5609 := by decide +kernel

private theorem ok_root_1_8_7_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l suffix5609 = some suffix5610 := by decide +kernel

private theorem ok_root_1_8_7_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r suffix5610 = some suffix5610 := by decide +kernel

private theorem ok_root_1_8_7_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l suffix5610 = some suffix5611 := by decide +kernel

private theorem ok_root_1_8_7_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r suffix5611 = some suffix5612 := by decide +kernel

private theorem ok_root_1_8_7_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l suffix5612 = some suffix5613 := by decide +kernel

private theorem ok_root_1_8_7_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.l T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r suffix5613 = some suffix5613 := by decide +kernel

private theorem ok_root_1_8_7_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.l suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_1_8_7_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.l T5_7.r.r suffix5646 = some suffix5667 := by decide +kernel

private theorem ok_root_1_8_7_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.l suffix5667 = some suffix5694 := by decide +kernel

private theorem ok_root_1_8_7_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.l T4_8.r.r T5_7.r.r suffix5694 = some suffix5695 := by decide +kernel

private theorem ok_root_1_8_7_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.l suffix5695 = some suffix5727 := by decide +kernel

private theorem ok_root_1_8_7_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.l T5_7.r.r suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_1_8_7_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.l suffix5728 = some suffix5729 := by decide +kernel

private theorem ok_root_1_8_7_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.l T3_1.r.r T4_8.r.r T5_7.r.r suffix5729 = some suffix5730 := by decide +kernel

private theorem ok_root_1_8_7_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.l suffix5730 = some suffix5763 := by decide +kernel

private theorem ok_root_1_8_7_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.l T5_7.r.r suffix5763 = some suffix5780 := by decide +kernel

private theorem ok_root_1_8_7_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.l suffix5780 = some suffix5811 := by decide +kernel

private theorem ok_root_1_8_7_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.l T4_8.r.r T5_7.r.r suffix5811 = some suffix5812 := by decide +kernel

private theorem ok_root_1_8_7_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.l suffix5812 = some suffix5845 := by decide +kernel

private theorem ok_root_1_8_7_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.l T5_7.r.r suffix5845 = some suffix5846 := by decide +kernel

private theorem ok_root_1_8_7_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.l.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.l suffix5846 = some suffix5847 := by decide +kernel

private theorem ok_root_1_8_7_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.r.r.v) T1_0.r.r T2_10.l.r T3_1.r.r T4_8.r.r T5_7.r.r suffix5847 = some suffix5848 := by decide +kernel

private theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_10.l T3_1.r T4_8.r T5_7.r suffix5563 = some suffix5848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_1.r T4_8.r T5_7.r suffix5564 = some suffix5848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5584)
            · exact ok_root_1_8_7_b23_b0
            · exact ok_root_1_8_7_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
            · exact ok_root_1_8_7_b23_b2
            · exact ok_root_1_8_7_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5587)
            · exact ok_root_1_8_7_b23_b4
            · exact ok_root_1_8_7_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
            · exact ok_root_1_8_7_b23_b6
            · exact ok_root_1_8_7_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
            · exact ok_root_1_8_7_b23_b8
            · exact ok_root_1_8_7_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
            · exact ok_root_1_8_7_b23_b10
            · exact ok_root_1_8_7_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_1_8_7_b23_b12
            · exact ok_root_1_8_7_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
            · exact ok_root_1_8_7_b23_b14
            · exact ok_root_1_8_7_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_1_8_7_b23_b16
            · exact ok_root_1_8_7_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5694)
            · exact ok_root_1_8_7_b23_b18
            · exact ok_root_1_8_7_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_1_8_7_b23_b20
            · exact ok_root_1_8_7_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_1_8_7_b23_b22
            · exact ok_root_1_8_7_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
            · exact ok_root_1_8_7_b23_b24
            · exact ok_root_1_8_7_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
            · exact ok_root_1_8_7_b23_b26
            · exact ok_root_1_8_7_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_1_8_7_b23_b28
            · exact ok_root_1_8_7_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5847)
            · exact ok_root_1_8_7_b23_b30
            · exact ok_root_1_8_7_b23_b31

private theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_10.r T3_1.l T4_8.l T5_7.l suffix5848 = some suffix5987 := by decide +kernel

private theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_10.r T3_1.l T4_8.l T5_7.r suffix5987 = some suffix5996 := by decide +kernel

private theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_10.r T3_1.l T4_8.r T5_7.l suffix5996 = some suffix6145 := by decide +kernel

private theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_10.r T3_1.l T4_8.r T5_7.r suffix6145 = some suffix6160 := by decide +kernel

private theorem ok_root_1_8_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix6161 = some suffix6172 := by decide +kernel

private theorem ok_root_1_8_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix6172 = some suffix6175 := by decide +kernel

private theorem ok_root_1_8_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix6175 = some suffix6205 := by decide +kernel

private theorem ok_root_1_8_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix6205 = some suffix6226 := by decide +kernel

private theorem ok_root_1_8_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix6226 = some suffix6227 := by decide +kernel

private theorem ok_root_1_8_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix6227 = some suffix6228 := by decide +kernel

private theorem ok_root_1_8_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix6228 = some suffix6242 := by decide +kernel

private theorem ok_root_1_8_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix6242 = some suffix6250 := by decide +kernel

private theorem ok_root_1_8_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix6250 = some suffix6250 := by decide +kernel

private theorem ok_root_1_8_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix6250 = some suffix6250 := by decide +kernel

private theorem ok_root_1_8_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix6250 = some suffix6251 := by decide +kernel

private theorem ok_root_1_8_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix6251 = some suffix6252 := by decide +kernel

private theorem ok_root_1_8_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix6252 = some suffix6252 := by decide +kernel

private theorem ok_root_1_8_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix6252 = some suffix6252 := by decide +kernel

private theorem ok_root_1_8_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix6252 = some suffix6253 := by decide +kernel

private theorem ok_root_1_8_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix6253 = some suffix6253 := by decide +kernel

private theorem ok_root_1_8_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.l.l T5_7.l.l suffix6253 = some suffix6269 := by decide +kernel

private theorem ok_root_1_8_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.l.l T5_7.l.r suffix6269 = some suffix6278 := by decide +kernel

private theorem ok_root_1_8_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.l.r T5_7.l.l suffix6278 = some suffix6311 := by decide +kernel

private theorem ok_root_1_8_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.l.r T5_7.l.r suffix6311 = some suffix6344 := by decide +kernel

private theorem ok_root_1_8_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.l.l T5_7.l.l suffix6344 = some suffix6345 := by decide +kernel

private theorem ok_root_1_8_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.l.l T5_7.l.r suffix6345 = some suffix6347 := by decide +kernel

private theorem ok_root_1_8_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.l.r T5_7.l.l suffix6347 = some suffix6375 := by decide +kernel

private theorem ok_root_1_8_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.l.r T5_7.l.r suffix6375 = some suffix6395 := by decide +kernel

private theorem ok_root_1_8_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.l.l T5_7.l.l suffix6395 = some suffix6396 := by decide +kernel

private theorem ok_root_1_8_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.l.l T5_7.l.r suffix6396 = some suffix6396 := by decide +kernel

private theorem ok_root_1_8_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.l.r T5_7.l.l suffix6396 = some suffix6407 := by decide +kernel

private theorem ok_root_1_8_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.l.r T5_7.l.r suffix6407 = some suffix6414 := by decide +kernel

private theorem ok_root_1_8_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.l.l T5_7.l.l suffix6414 = some suffix6414 := by decide +kernel

private theorem ok_root_1_8_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.l.l T5_7.l.r suffix6414 = some suffix6414 := by decide +kernel

private theorem ok_root_1_8_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.l.r T5_7.l.l suffix6414 = some suffix6417 := by decide +kernel

private theorem ok_root_1_8_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.l.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.l.r T5_7.l.r suffix6417 = some suffix6418 := by decide +kernel

private theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_0.r T2_10.r T3_1.r T4_8.l T5_7.l suffix6160 = some suffix6418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.r T3_1.r T4_8.l T5_7.l suffix6161 = some suffix6418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6172)
            · exact ok_root_1_8_7_b28_b0
            · exact ok_root_1_8_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
            · exact ok_root_1_8_7_b28_b2
            · exact ok_root_1_8_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6227)
            · exact ok_root_1_8_7_b28_b4
            · exact ok_root_1_8_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6242)
            · exact ok_root_1_8_7_b28_b6
            · exact ok_root_1_8_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
            · exact ok_root_1_8_7_b28_b8
            · exact ok_root_1_8_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
            · exact ok_root_1_8_7_b28_b10
            · exact ok_root_1_8_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_1_8_7_b28_b12
            · exact ok_root_1_8_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
            · exact ok_root_1_8_7_b28_b14
            · exact ok_root_1_8_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_1_8_7_b28_b16
            · exact ok_root_1_8_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_1_8_7_b28_b18
            · exact ok_root_1_8_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
            · exact ok_root_1_8_7_b28_b20
            · exact ok_root_1_8_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6375)
            · exact ok_root_1_8_7_b28_b22
            · exact ok_root_1_8_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
            · exact ok_root_1_8_7_b28_b24
            · exact ok_root_1_8_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6407)
            · exact ok_root_1_8_7_b28_b26
            · exact ok_root_1_8_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6414)
            · exact ok_root_1_8_7_b28_b28
            · exact ok_root_1_8_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_1_8_7_b28_b30
            · exact ok_root_1_8_7_b28_b31

private theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_0.r T2_10.r T3_1.r T4_8.l T5_7.r suffix6418 = some suffix6453 := by decide +kernel

private theorem ok_root_1_8_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.l suffix6454 = some suffix6483 := by decide +kernel

private theorem ok_root_1_8_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.r suffix6483 = some suffix6506 := by decide +kernel

private theorem ok_root_1_8_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.l suffix6506 = some suffix6507 := by decide +kernel

private theorem ok_root_1_8_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.r suffix6507 = some suffix6508 := by decide +kernel

private theorem ok_root_1_8_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.l suffix6508 = some suffix6509 := by decide +kernel

private theorem ok_root_1_8_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.r suffix6509 = some suffix6510 := by decide +kernel

private theorem ok_root_1_8_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.l suffix6510 = some suffix6511 := by decide +kernel

private theorem ok_root_1_8_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.r suffix6511 = some suffix6512 := by decide +kernel

private theorem ok_root_1_8_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.l suffix6512 = some suffix6513 := by decide +kernel

private theorem ok_root_1_8_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.r suffix6513 = some suffix6514 := by decide +kernel

private theorem ok_root_1_8_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.l suffix6514 = some suffix6515 := by decide +kernel

private theorem ok_root_1_8_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.r suffix6515 = some suffix6516 := by decide +kernel

private theorem ok_root_1_8_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.l suffix6516 = some suffix6517 := by decide +kernel

private theorem ok_root_1_8_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.r suffix6517 = some suffix6518 := by decide +kernel

private theorem ok_root_1_8_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.l suffix6518 = some suffix6518 := by decide +kernel

private theorem ok_root_1_8_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.l T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.r suffix6518 = some suffix6519 := by decide +kernel

private theorem ok_root_1_8_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.l suffix6519 = some suffix6552 := by decide +kernel

private theorem ok_root_1_8_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.r.l T5_7.l.r suffix6552 = some suffix6585 := by decide +kernel

private theorem ok_root_1_8_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.l suffix6585 = some suffix6612 := by decide +kernel

private theorem ok_root_1_8_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.l T4_8.r.r T5_7.l.r suffix6612 = some suffix6645 := by decide +kernel

private theorem ok_root_1_8_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.l suffix6645 = some suffix6677 := by decide +kernel

private theorem ok_root_1_8_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.r.l T5_7.l.r suffix6677 = some suffix6710 := by decide +kernel

private theorem ok_root_1_8_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.l suffix6710 = some suffix6711 := by decide +kernel

private theorem ok_root_1_8_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.l.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.l T3_1.r.r T4_8.r.r T5_7.l.r suffix6711 = some suffix6712 := by decide +kernel

private theorem ok_root_1_8_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.l suffix6712 = some suffix6736 := by decide +kernel

private theorem ok_root_1_8_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.r.l T5_7.l.r suffix6736 = some suffix6757 := by decide +kernel

private theorem ok_root_1_8_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.l suffix6757 = some suffix6764 := by decide +kernel

private theorem ok_root_1_8_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.l T4_8.r.r T5_7.l.r suffix6764 = some suffix6779 := by decide +kernel

private theorem ok_root_1_8_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.l suffix6779 = some suffix6789 := by decide +kernel

private theorem ok_root_1_8_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.r.l T5_7.l.r suffix6789 = some suffix6802 := by decide +kernel

private theorem ok_root_1_8_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.l suffix6802 = some suffix6803 := by decide +kernel

private theorem ok_root_1_8_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.r.r.v).add T3_1.r.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_0.r.r T2_10.r.r T3_1.r.r T4_8.r.r T5_7.l.r suffix6803 = some suffix6804 := by decide +kernel

private theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_0.r T2_10.r T3_1.r T4_8.r T5_7.l suffix6453 = some suffix6804 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.r T3_1.r T4_8.r T5_7.l suffix6454 = some suffix6804
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
            · exact ok_root_1_8_7_b30_b0
            · exact ok_root_1_8_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_1_8_7_b30_b2
            · exact ok_root_1_8_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
            · exact ok_root_1_8_7_b30_b4
            · exact ok_root_1_8_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6511)
            · exact ok_root_1_8_7_b30_b6
            · exact ok_root_1_8_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6513)
            · exact ok_root_1_8_7_b30_b8
            · exact ok_root_1_8_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_1_8_7_b30_b10
            · exact ok_root_1_8_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_1_8_7_b30_b12
            · exact ok_root_1_8_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
            · exact ok_root_1_8_7_b30_b14
            · exact ok_root_1_8_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
            · exact ok_root_1_8_7_b30_b16
            · exact ok_root_1_8_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6612)
            · exact ok_root_1_8_7_b30_b18
            · exact ok_root_1_8_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
            · exact ok_root_1_8_7_b30_b20
            · exact ok_root_1_8_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6711)
            · exact ok_root_1_8_7_b30_b22
            · exact ok_root_1_8_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
            · exact ok_root_1_8_7_b30_b24
            · exact ok_root_1_8_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6764)
            · exact ok_root_1_8_7_b30_b26
            · exact ok_root_1_8_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6789)
            · exact ok_root_1_8_7_b30_b28
            · exact ok_root_1_8_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6803)
            · exact ok_root_1_8_7_b30_b30
            · exact ok_root_1_8_7_b30_b31

private theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_0.r T2_10.r T3_1.r T4_8.r T5_7.r suffix6804 = some suffix6907 := by decide +kernel

private theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_0 T2_10 T3_1 T4_8 T5_7 suffix2214 = some suffix6907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_1 T4_8 T5_7 suffix2215 = some suffix6907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2358)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2357)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2631)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5563)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

private theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix6907 = some suffix6916 := by decide +kernel

private theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix6916 = some suffix6916 := by decide +kernel

private theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix6916 = some suffix6916 := by decide +kernel

private theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix6916 = some suffix6916 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix353 = some suffix6916 := by
  have h12 : allH [] run_root_1_8 suffix6916 = some suffix6916 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

private theorem ok_root_1_9 : run_root_1 T4_9 suffix6916 = some suffix6967 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix6967 = some suffix6969 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix6969 = some suffix6970 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix46 = some suffix6970 := by
  have h12 : allH [] run_root_1 suffix6970 = some suffix6970 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add v.v) T1_0 T2_10 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix6970 = some suffix6971 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix6971 = some suffix7009 := by decide +kernel

private noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_2.v).add v.v) T1_0 T2_10 T3_2 T4_2 v

private theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix7009 = some suffix7009 := by decide +kernel

private theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix7009 = some suffix7014 := by decide +kernel

private theorem ok_root_2_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.l suffix7015 = some suffix7018 := by decide +kernel

private theorem ok_root_2_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.l T5_5.r suffix7018 = some suffix7019 := by decide +kernel

private theorem ok_root_2_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.l suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_2_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.l T4_2.r T5_5.r suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_2_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.l suffix7019 = some suffix7034 := by decide +kernel

private theorem ok_root_2_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.l T5_5.r suffix7034 = some suffix7048 := by decide +kernel

private theorem ok_root_2_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.l suffix7048 = some suffix7050 := by decide +kernel

private theorem ok_root_2_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_2.r T4_2.r T5_5.r suffix7050 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.l suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.l T5_5.r suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.l suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.l T4_2.r T5_5.r suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.l suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.l T5_5.r suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.l suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_2.r T4_2.r T5_5.r suffix7052 = some suffix7052 := by decide +kernel

private theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.l suffix7052 = some suffix7056 := by decide +kernel

private theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.l T5_5.r suffix7056 = some suffix7057 := by decide +kernel

private theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.l suffix7057 = some suffix7058 := by decide +kernel

private theorem ok_root_2_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.l T4_2.r T5_5.r suffix7058 = some suffix7058 := by decide +kernel

private theorem ok_root_2_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.l suffix7058 = some suffix7224 := by decide +kernel

private theorem ok_root_2_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.l T5_5.r suffix7224 = some suffix7375 := by decide +kernel

private theorem ok_root_2_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.l suffix7375 = some suffix7425 := by decide +kernel

private theorem ok_root_2_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_2.r T4_2.r T5_5.r suffix7425 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.l suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.l T5_5.r suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.l suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.l T4_2.r T5_5.r suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.l suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_2_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.l T5_5.r suffix7477 = some suffix7478 := by decide +kernel

private theorem ok_root_2_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.l suffix7478 = some suffix7478 := by decide +kernel

private theorem ok_root_2_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_2.r T4_2.r T5_5.r suffix7478 = some suffix7478 := by decide +kernel

private theorem ok_root_2_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_2.v).add T5_5.v) T1_0 T2_10 T3_2 T4_2 T5_5 suffix7014 = some suffix7478 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_2 T4_2 T5_5 suffix7015 = some suffix7478
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7018)
            · exact ok_root_2_2_5_b0
            · exact ok_root_2_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
            · exact ok_root_2_2_5_b2
            · exact ok_root_2_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7034)
            · exact ok_root_2_2_5_b4
            · exact ok_root_2_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
            · exact ok_root_2_2_5_b6
            · exact ok_root_2_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b8
            · exact ok_root_2_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b10
            · exact ok_root_2_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b12
            · exact ok_root_2_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7052)
            · exact ok_root_2_2_5_b14
            · exact ok_root_2_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7056)
            · exact ok_root_2_2_5_b16
            · exact ok_root_2_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
            · exact ok_root_2_2_5_b18
            · exact ok_root_2_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7224)
            · exact ok_root_2_2_5_b20
            · exact ok_root_2_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_2_2_5_b22
            · exact ok_root_2_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b24
            · exact ok_root_2_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b26
            · exact ok_root_2_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_2_2_5_b28
            · exact ok_root_2_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_2_2_5_b30
            · exact ok_root_2_2_5_b31

private theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix7478 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2_8 : run_root_2_2 T5_8 suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix7482 = some suffix7482 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix7009 = some suffix7482 := by
  have h12 : allH [] run_root_2_2 suffix7482 = some suffix7482 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

private theorem ok_root_2_3 : run_root_2 T4_3 suffix7482 = some suffix7484 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix7484 = some suffix7485 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix7485 = some suffix7486 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix7486 = some suffix7486 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix7486 = some suffix7495 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix7495 = some suffix7606 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix7606 = some suffix7613 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix7613 = some suffix7613 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix7613 = some suffix7613 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix6970 = some suffix7613 := by
  have h12 : allH [] run_root_2 suffix7613 = some suffix7613 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_3.v).add v.v) T1_0 T2_10 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix7613 = some suffix7613 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix7613 = some suffix7653 := by decide +kernel

private noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_3.v).add T4_2.v).add v.v) T1_0 T2_10 T3_3 T4_2 v

private theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix7653 = some suffix7653 := by decide +kernel

private theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix7653 = some suffix7653 := by decide +kernel

private theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix7653 = some suffix7653 := by decide +kernel

private theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix7653 = some suffix7653 := by decide +kernel

private theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix7653 = some suffix7658 := by decide +kernel

private theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.l suffix7659 = some suffix7671 := by decide +kernel

private theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.l T5_5.r suffix7671 = some suffix7692 := by decide +kernel

private theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.l suffix7692 = some suffix7693 := by decide +kernel

private theorem ok_root_3_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.l T4_2.r T5_5.r suffix7693 = some suffix7698 := by decide +kernel

private theorem ok_root_3_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.l suffix7698 = some suffix7699 := by decide +kernel

private theorem ok_root_3_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.l T5_5.r suffix7699 = some suffix7700 := by decide +kernel

private theorem ok_root_3_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.l suffix7700 = some suffix7700 := by decide +kernel

private theorem ok_root_3_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.l T3_3.r T4_2.r T5_5.r suffix7700 = some suffix7701 := by decide +kernel

private theorem ok_root_3_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.l suffix7701 = some suffix7701 := by decide +kernel

private theorem ok_root_3_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.l T4_2.l T5_5.r suffix7701 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.l T4_2.r T5_5.l suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.l T4_2.r T5_5.r suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.r T4_2.l T5_5.l suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.r T4_2.l T5_5.r suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_10.r T3_3.r T4_2.r T5_5.l suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_10.r T3_3.r T4_2.r T5_5.r suffix7702 = some suffix7702 := by decide +kernel

private theorem ok_root_3_2_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_5.l.l suffix7703 = some suffix7704 := by decide +kernel

private theorem ok_root_3_2_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_5.l.r suffix7704 = some suffix7737 := by decide +kernel

private theorem ok_root_3_2_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_5.l.l suffix7737 = some suffix7738 := by decide +kernel

private theorem ok_root_3_2_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_5.l.r suffix7738 = some suffix7771 := by decide +kernel

private theorem ok_root_3_2_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_5.l.l suffix7771 = some suffix7772 := by decide +kernel

private theorem ok_root_3_2_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_5.l.r suffix7772 = some suffix7797 := by decide +kernel

private theorem ok_root_3_2_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_5.l.l suffix7797 = some suffix7798 := by decide +kernel

private theorem ok_root_3_2_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_5.l.r suffix7798 = some suffix7829 := by decide +kernel

private theorem ok_root_3_2_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_5.l.l suffix7829 = some suffix7829 := by decide +kernel

private theorem ok_root_3_2_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_5.l.r suffix7829 = some suffix7830 := by decide +kernel

private theorem ok_root_3_2_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_5.l.l suffix7830 = some suffix7830 := by decide +kernel

private theorem ok_root_3_2_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_5.l.r suffix7830 = some suffix7831 := by decide +kernel

private theorem ok_root_3_2_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_5.l.l suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_3_2_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_5.l.r suffix7831 = some suffix7832 := by decide +kernel

private theorem ok_root_3_2_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_5.l.l suffix7832 = some suffix7832 := by decide +kernel

private theorem ok_root_3_2_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_5.l.r suffix7832 = some suffix7833 := by decide +kernel

private theorem ok_root_3_2_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_5.l.l suffix7833 = some suffix7834 := by decide +kernel

private theorem ok_root_3_2_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_5.l.r suffix7834 = some suffix7867 := by decide +kernel

private theorem ok_root_3_2_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_5.l.l suffix7867 = some suffix7868 := by decide +kernel

private theorem ok_root_3_2_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_5.l.r suffix7868 = some suffix7901 := by decide +kernel

private theorem ok_root_3_2_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_5.l.l suffix7901 = some suffix7902 := by decide +kernel

private theorem ok_root_3_2_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_5.l.r suffix7902 = some suffix7933 := by decide +kernel

private theorem ok_root_3_2_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_5.l.l suffix7933 = some suffix7934 := by decide +kernel

private theorem ok_root_3_2_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_5.l.r suffix7934 = some suffix7967 := by decide +kernel

private theorem ok_root_3_2_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_5.l.l suffix7967 = some suffix7967 := by decide +kernel

private theorem ok_root_3_2_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_5.l.r suffix7967 = some suffix7968 := by decide +kernel

private theorem ok_root_3_2_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_5.l.l suffix7968 = some suffix7969 := by decide +kernel

private theorem ok_root_3_2_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_5.l.r suffix7969 = some suffix7970 := by decide +kernel

private theorem ok_root_3_2_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_5.l.l suffix7970 = some suffix7970 := by decide +kernel

private theorem ok_root_3_2_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_5.l.r suffix7970 = some suffix7971 := by decide +kernel

private theorem ok_root_3_2_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_5.l.l suffix7971 = some suffix7972 := by decide +kernel

private theorem ok_root_3_2_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_5.l.r suffix7972 = some suffix7973 := by decide +kernel

private theorem ok_root_3_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_3.l T4_2.l T5_5.l suffix7702 = some suffix7973 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_3.l T4_2.l T5_5.l suffix7703 = some suffix7973
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7829)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
            · exact ok_root_3_2_5_b16_b0
            · exact ok_root_3_2_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7738)
            · exact ok_root_3_2_5_b16_b2
            · exact ok_root_3_2_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7772)
            · exact ok_root_3_2_5_b16_b4
            · exact ok_root_3_2_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
            · exact ok_root_3_2_5_b16_b6
            · exact ok_root_3_2_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7829)
            · exact ok_root_3_2_5_b16_b8
            · exact ok_root_3_2_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7830)
            · exact ok_root_3_2_5_b16_b10
            · exact ok_root_3_2_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7831)
            · exact ok_root_3_2_5_b16_b12
            · exact ok_root_3_2_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7832)
            · exact ok_root_3_2_5_b16_b14
            · exact ok_root_3_2_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
            · exact ok_root_3_2_5_b16_b16
            · exact ok_root_3_2_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
            · exact ok_root_3_2_5_b16_b18
            · exact ok_root_3_2_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
            · exact ok_root_3_2_5_b16_b20
            · exact ok_root_3_2_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_3_2_5_b16_b22
            · exact ok_root_3_2_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
            · exact ok_root_3_2_5_b16_b24
            · exact ok_root_3_2_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_3_2_5_b16_b26
            · exact ok_root_3_2_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_3_2_5_b16_b28
            · exact ok_root_3_2_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7972)
            · exact ok_root_3_2_5_b16_b30
            · exact ok_root_3_2_5_b16_b31

private theorem ok_root_3_2_5_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_5.r.l suffix7974 = some suffix8007 := by decide +kernel

private theorem ok_root_3_2_5_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.l T5_5.r.r suffix8007 = some suffix8008 := by decide +kernel

private theorem ok_root_3_2_5_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_5.r.l suffix8008 = some suffix8041 := by decide +kernel

private theorem ok_root_3_2_5_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.l.r T5_5.r.r suffix8041 = some suffix8070 := by decide +kernel

private theorem ok_root_3_2_5_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_5.r.l suffix8070 = some suffix8103 := by decide +kernel

private theorem ok_root_3_2_5_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.l T5_5.r.r suffix8103 = some suffix8104 := by decide +kernel

private theorem ok_root_3_2_5_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_5.r.l suffix8104 = some suffix8137 := by decide +kernel

private theorem ok_root_3_2_5_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.l.r T5_5.r.r suffix8137 = some suffix8170 := by decide +kernel

private theorem ok_root_3_2_5_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_5.r.l suffix8170 = some suffix8171 := by decide +kernel

private theorem ok_root_3_2_5_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.l T5_5.r.r suffix8171 = some suffix8172 := by decide +kernel

private theorem ok_root_3_2_5_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_5.r.l suffix8172 = some suffix8173 := by decide +kernel

private theorem ok_root_3_2_5_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.l.r T5_5.r.r suffix8173 = some suffix8174 := by decide +kernel

private theorem ok_root_3_2_5_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_5.r.l suffix8174 = some suffix8175 := by decide +kernel

private theorem ok_root_3_2_5_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.l T5_5.r.r suffix8175 = some suffix8176 := by decide +kernel

private theorem ok_root_3_2_5_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_5.r.l suffix8176 = some suffix8177 := by decide +kernel

private theorem ok_root_3_2_5_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.l.r T5_5.r.r suffix8177 = some suffix8178 := by decide +kernel

private theorem ok_root_3_2_5_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_5.r.l suffix8178 = some suffix8209 := by decide +kernel

private theorem ok_root_3_2_5_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.l T5_5.r.r suffix8209 = some suffix8210 := by decide +kernel

private theorem ok_root_3_2_5_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_5.r.l suffix8210 = some suffix8243 := by decide +kernel

private theorem ok_root_3_2_5_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.l.r T5_5.r.r suffix8243 = some suffix8274 := by decide +kernel

private theorem ok_root_3_2_5_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_5.r.l suffix8274 = some suffix8307 := by decide +kernel

private theorem ok_root_3_2_5_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.l T5_5.r.r suffix8307 = some suffix8308 := by decide +kernel

private theorem ok_root_3_2_5_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_5.r.l suffix8308 = some suffix8341 := by decide +kernel

private theorem ok_root_3_2_5_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.l.r T5_5.r.r suffix8341 = some suffix8374 := by decide +kernel

private theorem ok_root_3_2_5_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_5.r.l suffix8374 = some suffix8375 := by decide +kernel

private theorem ok_root_3_2_5_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.l T5_5.r.r suffix8375 = some suffix8376 := by decide +kernel

private theorem ok_root_3_2_5_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_5.r.l suffix8376 = some suffix8377 := by decide +kernel

private theorem ok_root_3_2_5_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.l.r T5_5.r.r suffix8377 = some suffix8378 := by decide +kernel

private theorem ok_root_3_2_5_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_5.r.l suffix8378 = some suffix8379 := by decide +kernel

private theorem ok_root_3_2_5_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.l T5_5.r.r suffix8379 = some suffix8380 := by decide +kernel

private theorem ok_root_3_2_5_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_5.r.l suffix8380 = some suffix8381 := by decide +kernel

private theorem ok_root_3_2_5_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.l.r T5_5.r.r suffix8381 = some suffix8382 := by decide +kernel

private theorem ok_root_3_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_3.l T4_2.l T5_5.r suffix7973 = some suffix8382 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_3.l T4_2.l T5_5.r suffix7974 = some suffix8382
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
            · exact ok_root_3_2_5_b17_b0
            · exact ok_root_3_2_5_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8041)
            · exact ok_root_3_2_5_b17_b2
            · exact ok_root_3_2_5_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8103)
            · exact ok_root_3_2_5_b17_b4
            · exact ok_root_3_2_5_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8137)
            · exact ok_root_3_2_5_b17_b6
            · exact ok_root_3_2_5_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
            · exact ok_root_3_2_5_b17_b8
            · exact ok_root_3_2_5_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_3_2_5_b17_b10
            · exact ok_root_3_2_5_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
            · exact ok_root_3_2_5_b17_b12
            · exact ok_root_3_2_5_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
            · exact ok_root_3_2_5_b17_b14
            · exact ok_root_3_2_5_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
            · exact ok_root_3_2_5_b17_b16
            · exact ok_root_3_2_5_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
            · exact ok_root_3_2_5_b17_b18
            · exact ok_root_3_2_5_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8307)
            · exact ok_root_3_2_5_b17_b20
            · exact ok_root_3_2_5_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8341)
            · exact ok_root_3_2_5_b17_b22
            · exact ok_root_3_2_5_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8375)
            · exact ok_root_3_2_5_b17_b24
            · exact ok_root_3_2_5_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8377)
            · exact ok_root_3_2_5_b17_b26
            · exact ok_root_3_2_5_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8379)
            · exact ok_root_3_2_5_b17_b28
            · exact ok_root_3_2_5_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
            · exact ok_root_3_2_5_b17_b30
            · exact ok_root_3_2_5_b17_b31

private theorem ok_root_3_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_3.l T4_2.r T5_5.l suffix8382 = some suffix8508 := by decide +kernel

private theorem ok_root_3_2_5_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.l suffix8509 = some suffix8529 := by decide +kernel

private theorem ok_root_3_2_5_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.r suffix8529 = some suffix8530 := by decide +kernel

private theorem ok_root_3_2_5_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.l suffix8530 = some suffix8531 := by decide +kernel

private theorem ok_root_3_2_5_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.r suffix8531 = some suffix8532 := by decide +kernel

private theorem ok_root_3_2_5_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.l suffix8532 = some suffix8559 := by decide +kernel

private theorem ok_root_3_2_5_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.r suffix8559 = some suffix8560 := by decide +kernel

private theorem ok_root_3_2_5_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.l suffix8560 = some suffix8561 := by decide +kernel

private theorem ok_root_3_2_5_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.r suffix8561 = some suffix8562 := by decide +kernel

private theorem ok_root_3_2_5_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.l suffix8562 = some suffix8563 := by decide +kernel

private theorem ok_root_3_2_5_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.r suffix8563 = some suffix8564 := by decide +kernel

private theorem ok_root_3_2_5_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.l suffix8564 = some suffix8564 := by decide +kernel

private theorem ok_root_3_2_5_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.r suffix8564 = some suffix8564 := by decide +kernel

private theorem ok_root_3_2_5_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.l suffix8564 = some suffix8565 := by decide +kernel

private theorem ok_root_3_2_5_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.r suffix8565 = some suffix8566 := by decide +kernel

private theorem ok_root_3_2_5_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.l suffix8566 = some suffix8566 := by decide +kernel

private theorem ok_root_3_2_5_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.l T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.r suffix8566 = some suffix8566 := by decide +kernel

private theorem ok_root_3_2_5_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.l suffix8566 = some suffix8599 := by decide +kernel

private theorem ok_root_3_2_5_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.r.l T5_5.r.r suffix8599 = some suffix8626 := by decide +kernel

private theorem ok_root_3_2_5_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.l suffix8626 = some suffix8642 := by decide +kernel

private theorem ok_root_3_2_5_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.l T4_2.r.r T5_5.r.r suffix8642 = some suffix8643 := by decide +kernel

private theorem ok_root_3_2_5_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.l suffix8643 = some suffix8676 := by decide +kernel

private theorem ok_root_3_2_5_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.r.l T5_5.r.r suffix8676 = some suffix8709 := by decide +kernel

private theorem ok_root_3_2_5_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.l suffix8709 = some suffix8734 := by decide +kernel

private theorem ok_root_3_2_5_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.l T3_3.l.r T4_2.r.r T5_5.r.r suffix8734 = some suffix8749 := by decide +kernel

private theorem ok_root_3_2_5_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.l suffix8749 = some suffix8763 := by decide +kernel

private theorem ok_root_3_2_5_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.r.l T5_5.r.r suffix8763 = some suffix8769 := by decide +kernel

private theorem ok_root_3_2_5_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.l suffix8769 = some suffix8770 := by decide +kernel

private theorem ok_root_3_2_5_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.l T4_2.r.r T5_5.r.r suffix8770 = some suffix8771 := by decide +kernel

private theorem ok_root_3_2_5_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.l suffix8771 = some suffix8796 := by decide +kernel

private theorem ok_root_3_2_5_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.r.l T5_5.r.r suffix8796 = some suffix8813 := by decide +kernel

private theorem ok_root_3_2_5_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.l suffix8813 = some suffix8814 := by decide +kernel

private theorem ok_root_3_2_5_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_10.l.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_0.r.r T2_10.l.r T3_3.l.r T4_2.r.r T5_5.r.r suffix8814 = some suffix8815 := by decide +kernel

private theorem ok_root_3_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_3.l T4_2.r T5_5.r suffix8508 = some suffix8815 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_10.l T3_3.l T4_2.r T5_5.r suffix8509 = some suffix8815
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8562)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
            · exact ok_root_3_2_5_b19_b0
            · exact ok_root_3_2_5_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8531)
            · exact ok_root_3_2_5_b19_b2
            · exact ok_root_3_2_5_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
            · exact ok_root_3_2_5_b19_b4
            · exact ok_root_3_2_5_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8561)
            · exact ok_root_3_2_5_b19_b6
            · exact ok_root_3_2_5_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
            · exact ok_root_3_2_5_b19_b8
            · exact ok_root_3_2_5_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8564)
            · exact ok_root_3_2_5_b19_b10
            · exact ok_root_3_2_5_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8565)
            · exact ok_root_3_2_5_b19_b12
            · exact ok_root_3_2_5_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8566)
            · exact ok_root_3_2_5_b19_b14
            · exact ok_root_3_2_5_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
            · exact ok_root_3_2_5_b19_b16
            · exact ok_root_3_2_5_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
            · exact ok_root_3_2_5_b19_b18
            · exact ok_root_3_2_5_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8676)
            · exact ok_root_3_2_5_b19_b20
            · exact ok_root_3_2_5_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8734)
            · exact ok_root_3_2_5_b19_b22
            · exact ok_root_3_2_5_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8763)
            · exact ok_root_3_2_5_b19_b24
            · exact ok_root_3_2_5_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8770)
            · exact ok_root_3_2_5_b19_b26
            · exact ok_root_3_2_5_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8796)
            · exact ok_root_3_2_5_b19_b28
            · exact ok_root_3_2_5_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8814)
            · exact ok_root_3_2_5_b19_b30
            · exact ok_root_3_2_5_b19_b31

private theorem ok_root_3_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.l T3_3.r T4_2.l T5_5.l suffix8815 = some suffix8886 := by decide +kernel

private theorem ok_root_3_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.l T3_3.r T4_2.l T5_5.r suffix8886 = some suffix8981 := by decide +kernel

private theorem ok_root_3_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.l T3_3.r T4_2.r T5_5.l suffix8981 = some suffix9015 := by decide +kernel

private theorem ok_root_3_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.l T3_3.r T4_2.r T5_5.r suffix9015 = some suffix9102 := by decide +kernel

private theorem ok_root_3_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_3.l T4_2.l T5_5.l suffix9102 = some suffix9103 := by decide +kernel

private theorem ok_root_3_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_3.l T4_2.l T5_5.r suffix9103 = some suffix9104 := by decide +kernel

private theorem ok_root_3_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_3.l T4_2.r T5_5.l suffix9104 = some suffix9104 := by decide +kernel

private theorem ok_root_3_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_3.l T4_2.r T5_5.r suffix9104 = some suffix9107 := by decide +kernel

private theorem ok_root_3_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_10.r T3_3.r T4_2.l T5_5.l suffix9107 = some suffix9108 := by decide +kernel

private theorem ok_root_3_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_10.r T3_3.r T4_2.l T5_5.r suffix9108 = some suffix9109 := by decide +kernel

private theorem ok_root_3_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_10.r T3_3.r T4_2.r T5_5.l suffix9109 = some suffix9109 := by decide +kernel

private theorem ok_root_3_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_10.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_10.r T3_3.r T4_2.r T5_5.r suffix9109 = some suffix9110 := by decide +kernel

private theorem ok_root_3_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_3.v).add T4_2.v).add T5_5.v) T1_0 T2_10 T3_3 T4_2 T5_5 suffix7658 = some suffix9110 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_10 T3_3 T4_2 T5_5 suffix7659 = some suffix9110
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
            · exact ok_root_3_2_5_b0
            · exact ok_root_3_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7693)
            · exact ok_root_3_2_5_b2
            · exact ok_root_3_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7699)
            · exact ok_root_3_2_5_b4
            · exact ok_root_3_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
            · exact ok_root_3_2_5_b6
            · exact ok_root_3_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
            · exact ok_root_3_2_5_b8
            · exact ok_root_3_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
            · exact ok_root_3_2_5_b10
            · exact ok_root_3_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
            · exact ok_root_3_2_5_b12
            · exact ok_root_3_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
            · exact ok_root_3_2_5_b14
            · exact ok_root_3_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
            · exact ok_root_3_2_5_b16
            · exact ok_root_3_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_3_2_5_b18
            · exact ok_root_3_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_3_2_5_b20
            · exact ok_root_3_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9015)
            · exact ok_root_3_2_5_b22
            · exact ok_root_3_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9103)
            · exact ok_root_3_2_5_b24
            · exact ok_root_3_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9104)
            · exact ok_root_3_2_5_b26
            · exact ok_root_3_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9108)
            · exact ok_root_3_2_5_b28
            · exact ok_root_3_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9109)
            · exact ok_root_3_2_5_b30
            · exact ok_root_3_2_5_b31

private theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix9110 = some suffix9175 := by decide +kernel

private theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix9175 = some suffix9176 := by decide +kernel

private theorem ok_root_3_2_8 : run_root_3_2 T5_8 suffix9176 = some suffix9177 := by decide +kernel

private theorem ok_root_3_2_9 : run_root_3_2 T5_9 suffix9177 = some suffix9178 := by decide +kernel

private theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix9178 = some suffix9178 := by decide +kernel

private theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix9178 = some suffix9178 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix7653 = some suffix9178 := by
  have h12 : allH [] run_root_3_2 suffix9178 = some suffix9178 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

private theorem ok_root_3_3 : run_root_3 T4_3 suffix9178 = some suffix9186 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix9186 = some suffix9188 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix9188 = some suffix9190 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix9191 = some suffix9191 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix9191 = some suffix9194 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix9194 = some suffix9195 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix9195 = some suffix9195 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix9195 = some suffix9195 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix7613 = some suffix9195 := by
  have h12 : allH [] run_root_3 suffix9195 = some suffix9195 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix9195 = some suffix9234 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix9234 = some suffix9257 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9257 = some suffix9275 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9275 = some suffix9378 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9378 = some suffix9512 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9512 = some suffix9522 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix9522 = some suffix9523 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9523 = some suffix9525 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_10.v) T1_0 T2_10 L3 L4 L5 suffix0 = some suffix9525 := by
  have h12 : allH [] run_root suffix9525 = some suffix9525 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_10 L3 L4 L5 hs_0_10 = true := by
  rw [Replay00_10.original]
  exact Replay00_10.checked
#print axioms sub2_0_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
