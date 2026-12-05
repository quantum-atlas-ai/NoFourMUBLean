import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_2.v).add v.v) T1_8 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add v.v) T1_8 T2_2 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix46 = some suffix46 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix46 = some suffix48 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix48 = some suffix53 := by decide +kernel

private noncomputable def run_root_1_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_3.v).add v.v) T1_8 T2_2 T3_1 T4_3 v

private theorem ok_root_1_3_0 : run_root_1_3 T5_0 suffix53 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_1 : run_root_1_3 T5_1 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_2 : run_root_1_3 T5_2 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_3 : run_root_1_3 T5_3 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_4 : run_root_1_3 T5_4 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_5 : run_root_1_3 T5_5 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_6 : run_root_1_3 T5_6 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_7 : run_root_1_3 T5_7 suffix54 = some suffix54 := by decide +kernel

private theorem ok_root_1_3_8 : run_root_1_3 T5_8 suffix54 = some suffix55 := by decide +kernel

private theorem ok_root_1_3_9 : run_root_1_3 T5_9 suffix55 = some suffix59 := by decide +kernel

private theorem ok_root_1_3_10 : run_root_1_3 T5_10 suffix59 = some suffix221 := by decide +kernel

private theorem ok_root_1_3_11 : run_root_1_3 T5_11 suffix221 = some suffix324 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix53 = some suffix324 := by
  have h12 : allH [] run_root_1_3 suffix324 = some suffix324 := rfl
  have h11 := prepend (f := run_root_1_3) ok_root_1_3_11 h12
  have h10 := prepend (f := run_root_1_3) ok_root_1_3_10 h11
  have h9 := prepend (f := run_root_1_3) ok_root_1_3_9 h10
  have h8 := prepend (f := run_root_1_3) ok_root_1_3_8 h9
  have h7 := prepend (f := run_root_1_3) ok_root_1_3_7 h8
  have h6 := prepend (f := run_root_1_3) ok_root_1_3_6 h7
  have h5 := prepend (f := run_root_1_3) ok_root_1_3_5 h6
  have h4 := prepend (f := run_root_1_3) ok_root_1_3_4 h5
  have h3 := prepend (f := run_root_1_3) ok_root_1_3_3 h4
  have h2 := prepend (f := run_root_1_3) ok_root_1_3_2 h3
  have h1 := prepend (f := run_root_1_3) ok_root_1_3_1 h2
  have h0 := prepend (f := run_root_1_3) ok_root_1_3_0 h1
  exact h0

private noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add v.v) T1_8 T2_2 T3_1 T4_4 v

private theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix324 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix333 = some suffix333 := by decide +kernel

private theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix333 = some suffix336 := by decide +kernel

private theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.l suffix337 = some suffix338 := by decide +kernel

private theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.r suffix338 = some suffix459 := by decide +kernel

private theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.l suffix459 = some suffix460 := by decide +kernel

private theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.r suffix460 = some suffix461 := by decide +kernel

private theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.l suffix461 = some suffix462 := by decide +kernel

private theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.r suffix462 = some suffix597 := by decide +kernel

private theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.l suffix597 = some suffix597 := by decide +kernel

private theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.r suffix597 = some suffix604 := by decide +kernel

private theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.l suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.r suffix605 = some suffix614 := by decide +kernel

private theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.l suffix614 = some suffix614 := by decide +kernel

private theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.r suffix614 = some suffix615 := by decide +kernel

private theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.l suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.r suffix616 = some suffix622 := by decide +kernel

private theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.l suffix622 = some suffix622 := by decide +kernel

private theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.r suffix622 = some suffix623 := by decide +kernel

private theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.l suffix623 = some suffix640 := by decide +kernel

private theorem ok_root_1_4_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l suffix641 = some suffix642 := by decide +kernel

private theorem ok_root_1_4_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r suffix642 = some suffix643 := by decide +kernel

private theorem ok_root_1_4_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l suffix643 = some suffix644 := by decide +kernel

private theorem ok_root_1_4_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r suffix644 = some suffix645 := by decide +kernel

private theorem ok_root_1_4_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l suffix645 = some suffix646 := by decide +kernel

private theorem ok_root_1_4_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r suffix646 = some suffix679 := by decide +kernel

private theorem ok_root_1_4_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l suffix679 = some suffix712 := by decide +kernel

private theorem ok_root_1_4_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r suffix712 = some suffix745 := by decide +kernel

private theorem ok_root_1_4_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l suffix745 = some suffix746 := by decide +kernel

private theorem ok_root_1_4_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r suffix746 = some suffix747 := by decide +kernel

private theorem ok_root_1_4_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l suffix747 = some suffix748 := by decide +kernel

private theorem ok_root_1_4_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r suffix748 = some suffix749 := by decide +kernel

private theorem ok_root_1_4_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l suffix749 = some suffix782 := by decide +kernel

private theorem ok_root_1_4_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r suffix782 = some suffix815 := by decide +kernel

private theorem ok_root_1_4_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_1_4_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r suffix816 = some suffix849 := by decide +kernel

private theorem ok_root_1_4_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l suffix849 = some suffix850 := by decide +kernel

private theorem ok_root_1_4_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r suffix850 = some suffix851 := by decide +kernel

private theorem ok_root_1_4_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l suffix851 = some suffix852 := by decide +kernel

private theorem ok_root_1_4_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_1_4_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l suffix853 = some suffix854 := by decide +kernel

private theorem ok_root_1_4_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r suffix854 = some suffix887 := by decide +kernel

private theorem ok_root_1_4_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l suffix887 = some suffix919 := by decide +kernel

private theorem ok_root_1_4_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r suffix919 = some suffix952 := by decide +kernel

private theorem ok_root_1_4_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l suffix952 = some suffix953 := by decide +kernel

private theorem ok_root_1_4_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r suffix953 = some suffix954 := by decide +kernel

private theorem ok_root_1_4_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l suffix954 = some suffix955 := by decide +kernel

private theorem ok_root_1_4_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r suffix955 = some suffix956 := by decide +kernel

private theorem ok_root_1_4_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l suffix956 = some suffix957 := by decide +kernel

private theorem ok_root_1_4_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r suffix957 = some suffix990 := by decide +kernel

private theorem ok_root_1_4_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l suffix990 = some suffix1023 := by decide +kernel

private theorem ok_root_1_4_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r suffix1023 = some suffix1056 := by decide +kernel

private theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.r suffix640 = some suffix1056 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.r suffix641 = some suffix1056
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_1_4_10_b17_b0
            · exact ok_root_1_4_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_1_4_10_b17_b2
            · exact ok_root_1_4_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_1_4_10_b17_b4
            · exact ok_root_1_4_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_1_4_10_b17_b6
            · exact ok_root_1_4_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_1_4_10_b17_b8
            · exact ok_root_1_4_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix748)
            · exact ok_root_1_4_10_b17_b10
            · exact ok_root_1_4_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_1_4_10_b17_b12
            · exact ok_root_1_4_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_1_4_10_b17_b14
            · exact ok_root_1_4_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b17_b16
            · exact ok_root_1_4_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_4_10_b17_b18
            · exact ok_root_1_4_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_1_4_10_b17_b20
            · exact ok_root_1_4_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_1_4_10_b17_b22
            · exact ok_root_1_4_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_1_4_10_b17_b24
            · exact ok_root_1_4_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_1_4_10_b17_b26
            · exact ok_root_1_4_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
            · exact ok_root_1_4_10_b17_b28
            · exact ok_root_1_4_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_1_4_10_b17_b30
            · exact ok_root_1_4_10_b17_b31

private theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.l suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.r suffix1057 = some suffix1232 := by decide +kernel

private theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_1_4_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l suffix1234 = some suffix1235 := by decide +kernel

private theorem ok_root_1_4_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r suffix1235 = some suffix1268 := by decide +kernel

private theorem ok_root_1_4_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l suffix1268 = some suffix1291 := by decide +kernel

private theorem ok_root_1_4_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r suffix1291 = some suffix1324 := by decide +kernel

private theorem ok_root_1_4_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l suffix1324 = some suffix1325 := by decide +kernel

private theorem ok_root_1_4_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r suffix1325 = some suffix1344 := by decide +kernel

private theorem ok_root_1_4_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l suffix1344 = some suffix1345 := by decide +kernel

private theorem ok_root_1_4_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r suffix1345 = some suffix1369 := by decide +kernel

private theorem ok_root_1_4_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l suffix1369 = some suffix1370 := by decide +kernel

private theorem ok_root_1_4_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r suffix1370 = some suffix1403 := by decide +kernel

private theorem ok_root_1_4_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l suffix1403 = some suffix1404 := by decide +kernel

private theorem ok_root_1_4_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r suffix1404 = some suffix1437 := by decide +kernel

private theorem ok_root_1_4_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l suffix1437 = some suffix1438 := by decide +kernel

private theorem ok_root_1_4_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r suffix1438 = some suffix1449 := by decide +kernel

private theorem ok_root_1_4_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_1_4_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r suffix1450 = some suffix1473 := by decide +kernel

private theorem ok_root_1_4_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.l suffix1473 = some suffix1474 := by decide +kernel

private theorem ok_root_1_4_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_10.r.r suffix1474 = some suffix1499 := by decide +kernel

private theorem ok_root_1_4_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.l suffix1499 = some suffix1517 := by decide +kernel

private theorem ok_root_1_4_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_10.r.r suffix1517 = some suffix1550 := by decide +kernel

private theorem ok_root_1_4_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.l suffix1550 = some suffix1550 := by decide +kernel

private theorem ok_root_1_4_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_10.r.r suffix1550 = some suffix1551 := by decide +kernel

private theorem ok_root_1_4_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.l suffix1551 = some suffix1552 := by decide +kernel

private theorem ok_root_1_4_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_10.r.r suffix1552 = some suffix1574 := by decide +kernel

private theorem ok_root_1_4_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.l suffix1574 = some suffix1575 := by decide +kernel

private theorem ok_root_1_4_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_10.r.r suffix1575 = some suffix1606 := by decide +kernel

private theorem ok_root_1_4_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.l suffix1606 = some suffix1607 := by decide +kernel

private theorem ok_root_1_4_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_10.r.r suffix1607 = some suffix1640 := by decide +kernel

private theorem ok_root_1_4_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.l suffix1640 = some suffix1641 := by decide +kernel

private theorem ok_root_1_4_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_10.r.r suffix1641 = some suffix1642 := by decide +kernel

private theorem ok_root_1_4_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.l suffix1642 = some suffix1643 := by decide +kernel

private theorem ok_root_1_4_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_10.r.r suffix1643 = some suffix1668 := by decide +kernel

private theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.r suffix1233 = some suffix1668 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.l T5_10.r suffix1234 = some suffix1668
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_1_4_10_b21_b0
            · exact ok_root_1_4_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_1_4_10_b21_b2
            · exact ok_root_1_4_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_1_4_10_b21_b4
            · exact ok_root_1_4_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_1_4_10_b21_b6
            · exact ok_root_1_4_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_1_4_10_b21_b8
            · exact ok_root_1_4_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
            · exact ok_root_1_4_10_b21_b10
            · exact ok_root_1_4_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_1_4_10_b21_b12
            · exact ok_root_1_4_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_1_4_10_b21_b14
            · exact ok_root_1_4_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1474)
            · exact ok_root_1_4_10_b21_b16
            · exact ok_root_1_4_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
            · exact ok_root_1_4_10_b21_b18
            · exact ok_root_1_4_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_1_4_10_b21_b20
            · exact ok_root_1_4_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1552)
            · exact ok_root_1_4_10_b21_b22
            · exact ok_root_1_4_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
            · exact ok_root_1_4_10_b21_b24
            · exact ok_root_1_4_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1607)
            · exact ok_root_1_4_10_b21_b26
            · exact ok_root_1_4_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
            · exact ok_root_1_4_10_b21_b28
            · exact ok_root_1_4_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
            · exact ok_root_1_4_10_b21_b30
            · exact ok_root_1_4_10_b21_b31

private theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.l suffix1668 = some suffix1669 := by decide +kernel

private theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_10.r suffix1669 = some suffix1909 := by decide +kernel

private theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.l suffix1909 = some suffix1910 := by decide +kernel

private theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_10.r suffix1910 = some suffix1991 := by decide +kernel

private theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.l suffix1991 = some suffix1992 := by decide +kernel

private theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_10.r suffix1992 = some suffix2041 := by decide +kernel

private theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.l suffix2041 = some suffix2042 := by decide +kernel

private theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_10.r suffix2042 = some suffix2128 := by decide +kernel

private theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.l suffix2128 = some suffix2129 := by decide +kernel

private theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_10.r suffix2129 = some suffix2175 := by decide +kernel

private theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_8 T2_2 T3_1 T4_4 T5_10 suffix336 = some suffix2175 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_1 T4_4 T5_10 suffix337 = some suffix2175
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix338)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix462)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1910)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

private theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.l suffix2176 = some suffix2313 := by decide +kernel

private theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_11.r suffix2313 = some suffix2316 := by decide +kernel

private theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.l suffix2316 = some suffix2323 := by decide +kernel

private theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_11.r suffix2323 = some suffix2324 := by decide +kernel

private theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.l suffix2324 = some suffix2557 := by decide +kernel

private theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_11.r suffix2557 = some suffix2564 := by decide +kernel

private theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2564 = some suffix2573 := by decide +kernel

private theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_11.r suffix2573 = some suffix2574 := by decide +kernel

private theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.l suffix2574 = some suffix2577 := by decide +kernel

private theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_11.r suffix2577 = some suffix2577 := by decide +kernel

private theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.l suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_11.r suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.l suffix2578 = some suffix2584 := by decide +kernel

private theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_11.r suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.l suffix2585 = some suffix2590 := by decide +kernel

private theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_11.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_1_4_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_1_4_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r suffix2593 = some suffix2594 := by decide +kernel

private theorem ok_root_1_4_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l suffix2594 = some suffix2595 := by decide +kernel

private theorem ok_root_1_4_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r suffix2595 = some suffix2596 := by decide +kernel

private theorem ok_root_1_4_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l suffix2596 = some suffix2629 := by decide +kernel

private theorem ok_root_1_4_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r suffix2629 = some suffix2659 := by decide +kernel

private theorem ok_root_1_4_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l suffix2659 = some suffix2692 := by decide +kernel

private theorem ok_root_1_4_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r suffix2692 = some suffix2725 := by decide +kernel

private theorem ok_root_1_4_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_1_4_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_1_4_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_1_4_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r suffix2728 = some suffix2729 := by decide +kernel

private theorem ok_root_1_4_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l suffix2729 = some suffix2761 := by decide +kernel

private theorem ok_root_1_4_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r suffix2761 = some suffix2778 := by decide +kernel

private theorem ok_root_1_4_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l suffix2778 = some suffix2811 := by decide +kernel

private theorem ok_root_1_4_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r suffix2811 = some suffix2841 := by decide +kernel

private theorem ok_root_1_4_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.l suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_1_4_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_11.l.r suffix2842 = some suffix2843 := by decide +kernel

private theorem ok_root_1_4_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.l suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_1_4_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_11.l.r suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_1_4_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.l suffix2845 = some suffix2878 := by decide +kernel

private theorem ok_root_1_4_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_11.l.r suffix2878 = some suffix2911 := by decide +kernel

private theorem ok_root_1_4_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.l suffix2911 = some suffix2944 := by decide +kernel

private theorem ok_root_1_4_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_11.l.r suffix2944 = some suffix2977 := by decide +kernel

private theorem ok_root_1_4_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.l suffix2977 = some suffix2978 := by decide +kernel

private theorem ok_root_1_4_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_11.l.r suffix2978 = some suffix2979 := by decide +kernel

private theorem ok_root_1_4_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.l suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_1_4_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_11.l.r suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_1_4_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.l suffix2981 = some suffix3014 := by decide +kernel

private theorem ok_root_1_4_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_11.l.r suffix3014 = some suffix3040 := by decide +kernel

private theorem ok_root_1_4_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.l suffix3040 = some suffix3073 := by decide +kernel

private theorem ok_root_1_4_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_11.l.r suffix3073 = some suffix3106 := by decide +kernel

private theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.l suffix2591 = some suffix3106 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.l suffix2592 = some suffix3106
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
            · exact ok_root_1_4_11_b16_b0
            · exact ok_root_1_4_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
            · exact ok_root_1_4_11_b16_b2
            · exact ok_root_1_4_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2629)
            · exact ok_root_1_4_11_b16_b4
            · exact ok_root_1_4_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_1_4_11_b16_b6
            · exact ok_root_1_4_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_1_4_11_b16_b8
            · exact ok_root_1_4_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_1_4_11_b16_b10
            · exact ok_root_1_4_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
            · exact ok_root_1_4_11_b16_b12
            · exact ok_root_1_4_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_1_4_11_b16_b14
            · exact ok_root_1_4_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_1_4_11_b16_b16
            · exact ok_root_1_4_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_1_4_11_b16_b18
            · exact ok_root_1_4_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_1_4_11_b16_b20
            · exact ok_root_1_4_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
            · exact ok_root_1_4_11_b16_b22
            · exact ok_root_1_4_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_1_4_11_b16_b24
            · exact ok_root_1_4_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_1_4_11_b16_b26
            · exact ok_root_1_4_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_1_4_11_b16_b28
            · exact ok_root_1_4_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3073)
            · exact ok_root_1_4_11_b16_b30
            · exact ok_root_1_4_11_b16_b31

private theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_11.r suffix3106 = some suffix3235 := by decide +kernel

private theorem ok_root_1_4_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix3236 = some suffix3237 := by decide +kernel

private theorem ok_root_1_4_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix3237 = some suffix3238 := by decide +kernel

private theorem ok_root_1_4_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix3238 = some suffix3239 := by decide +kernel

private theorem ok_root_1_4_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix3239 = some suffix3239 := by decide +kernel

private theorem ok_root_1_4_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix3239 = some suffix3272 := by decide +kernel

private theorem ok_root_1_4_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix3272 = some suffix3303 := by decide +kernel

private theorem ok_root_1_4_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix3303 = some suffix3304 := by decide +kernel

private theorem ok_root_1_4_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix3304 = some suffix3305 := by decide +kernel

private theorem ok_root_1_4_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix3305 = some suffix3306 := by decide +kernel

private theorem ok_root_1_4_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix3306 = some suffix3307 := by decide +kernel

private theorem ok_root_1_4_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix3307 = some suffix3308 := by decide +kernel

private theorem ok_root_1_4_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix3308 = some suffix3308 := by decide +kernel

private theorem ok_root_1_4_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix3308 = some suffix3341 := by decide +kernel

private theorem ok_root_1_4_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix3341 = some suffix3369 := by decide +kernel

private theorem ok_root_1_4_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix3369 = some suffix3370 := by decide +kernel

private theorem ok_root_1_4_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix3370 = some suffix3371 := by decide +kernel

private theorem ok_root_1_4_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix3371 = some suffix3372 := by decide +kernel

private theorem ok_root_1_4_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix3372 = some suffix3373 := by decide +kernel

private theorem ok_root_1_4_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix3373 = some suffix3374 := by decide +kernel

private theorem ok_root_1_4_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix3374 = some suffix3375 := by decide +kernel

private theorem ok_root_1_4_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix3375 = some suffix3408 := by decide +kernel

private theorem ok_root_1_4_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix3408 = some suffix3441 := by decide +kernel

private theorem ok_root_1_4_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix3441 = some suffix3472 := by decide +kernel

private theorem ok_root_1_4_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix3472 = some suffix3502 := by decide +kernel

private theorem ok_root_1_4_11_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_1_4_11_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix3503 = some suffix3504 := by decide +kernel

private theorem ok_root_1_4_11_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix3504 = some suffix3505 := by decide +kernel

private theorem ok_root_1_4_11_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix3505 = some suffix3506 := by decide +kernel

private theorem ok_root_1_4_11_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix3506 = some suffix3539 := by decide +kernel

private theorem ok_root_1_4_11_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix3539 = some suffix3572 := by decide +kernel

private theorem ok_root_1_4_11_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix3572 = some suffix3605 := by decide +kernel

private theorem ok_root_1_4_11_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix3605 = some suffix3636 := by decide +kernel

private theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_11.l suffix3235 = some suffix3636 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.r T5_11.l suffix3236 = some suffix3636
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
            · exact ok_root_1_4_11_b18_b0
            · exact ok_root_1_4_11_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_1_4_11_b18_b2
            · exact ok_root_1_4_11_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_1_4_11_b18_b4
            · exact ok_root_1_4_11_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_1_4_11_b18_b6
            · exact ok_root_1_4_11_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_1_4_11_b18_b8
            · exact ok_root_1_4_11_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_1_4_11_b18_b10
            · exact ok_root_1_4_11_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
            · exact ok_root_1_4_11_b18_b12
            · exact ok_root_1_4_11_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3370)
            · exact ok_root_1_4_11_b18_b14
            · exact ok_root_1_4_11_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_1_4_11_b18_b16
            · exact ok_root_1_4_11_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_1_4_11_b18_b18
            · exact ok_root_1_4_11_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_1_4_11_b18_b20
            · exact ok_root_1_4_11_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_1_4_11_b18_b22
            · exact ok_root_1_4_11_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_1_4_11_b18_b24
            · exact ok_root_1_4_11_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
            · exact ok_root_1_4_11_b18_b26
            · exact ok_root_1_4_11_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3539)
            · exact ok_root_1_4_11_b18_b28
            · exact ok_root_1_4_11_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
            · exact ok_root_1_4_11_b18_b30
            · exact ok_root_1_4_11_b18_b31

private theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_11.r suffix3636 = some suffix3766 := by decide +kernel

private theorem ok_root_1_4_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.l suffix3767 = some suffix3800 := by decide +kernel

private theorem ok_root_1_4_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.r suffix3800 = some suffix3833 := by decide +kernel

private theorem ok_root_1_4_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.l suffix3833 = some suffix3866 := by decide +kernel

private theorem ok_root_1_4_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.r suffix3866 = some suffix3899 := by decide +kernel

private theorem ok_root_1_4_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.l suffix3899 = some suffix3927 := by decide +kernel

private theorem ok_root_1_4_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.r suffix3927 = some suffix3954 := by decide +kernel

private theorem ok_root_1_4_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.l suffix3954 = some suffix3987 := by decide +kernel

private theorem ok_root_1_4_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.r suffix3987 = some suffix4020 := by decide +kernel

private theorem ok_root_1_4_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.l suffix4020 = some suffix4053 := by decide +kernel

private theorem ok_root_1_4_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.r suffix4053 = some suffix4079 := by decide +kernel

private theorem ok_root_1_4_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.l suffix4079 = some suffix4112 := by decide +kernel

private theorem ok_root_1_4_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.r suffix4112 = some suffix4145 := by decide +kernel

private theorem ok_root_1_4_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l suffix4145 = some suffix4164 := by decide +kernel

private theorem ok_root_1_4_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r suffix4164 = some suffix4172 := by decide +kernel

private theorem ok_root_1_4_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l suffix4172 = some suffix4205 := by decide +kernel

private theorem ok_root_1_4_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r suffix4205 = some suffix4235 := by decide +kernel

private theorem ok_root_1_4_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.l suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_1_4_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.r suffix4268 = some suffix4301 := by decide +kernel

private theorem ok_root_1_4_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.l suffix4301 = some suffix4334 := by decide +kernel

private theorem ok_root_1_4_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.r suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_1_4_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.l suffix4367 = some suffix4368 := by decide +kernel

private theorem ok_root_1_4_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.r suffix4368 = some suffix4394 := by decide +kernel

private theorem ok_root_1_4_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.l suffix4394 = some suffix4427 := by decide +kernel

private theorem ok_root_1_4_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.r suffix4427 = some suffix4460 := by decide +kernel

private theorem ok_root_1_4_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.l suffix4460 = some suffix4493 := by decide +kernel

private theorem ok_root_1_4_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.r suffix4493 = some suffix4522 := by decide +kernel

private theorem ok_root_1_4_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.l suffix4522 = some suffix4555 := by decide +kernel

private theorem ok_root_1_4_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.r suffix4555 = some suffix4588 := by decide +kernel

private theorem ok_root_1_4_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l suffix4588 = some suffix4609 := by decide +kernel

private theorem ok_root_1_4_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r suffix4609 = some suffix4626 := by decide +kernel

private theorem ok_root_1_4_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l suffix4626 = some suffix4659 := by decide +kernel

private theorem ok_root_1_4_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r suffix4659 = some suffix4692 := by decide +kernel

private theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_11.l suffix3766 = some suffix4692 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.l T5_11.l suffix3767 = some suffix4692
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_1_4_11_b20_b0
            · exact ok_root_1_4_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
            · exact ok_root_1_4_11_b20_b2
            · exact ok_root_1_4_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
            · exact ok_root_1_4_11_b20_b4
            · exact ok_root_1_4_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_1_4_11_b20_b6
            · exact ok_root_1_4_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
            · exact ok_root_1_4_11_b20_b8
            · exact ok_root_1_4_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
            · exact ok_root_1_4_11_b20_b10
            · exact ok_root_1_4_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_1_4_11_b20_b12
            · exact ok_root_1_4_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4205)
            · exact ok_root_1_4_11_b20_b14
            · exact ok_root_1_4_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_1_4_11_b20_b16
            · exact ok_root_1_4_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_1_4_11_b20_b18
            · exact ok_root_1_4_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4368)
            · exact ok_root_1_4_11_b20_b20
            · exact ok_root_1_4_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
            · exact ok_root_1_4_11_b20_b22
            · exact ok_root_1_4_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
            · exact ok_root_1_4_11_b20_b24
            · exact ok_root_1_4_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4555)
            · exact ok_root_1_4_11_b20_b26
            · exact ok_root_1_4_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
            · exact ok_root_1_4_11_b20_b28
            · exact ok_root_1_4_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
            · exact ok_root_1_4_11_b20_b30
            · exact ok_root_1_4_11_b20_b31

private theorem ok_root_1_4_11_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.r.l suffix4693 = some suffix4712 := by decide +kernel

private theorem ok_root_1_4_11_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.r.r suffix4712 = some suffix4713 := by decide +kernel

private theorem ok_root_1_4_11_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.r.l suffix4713 = some suffix4738 := by decide +kernel

private theorem ok_root_1_4_11_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.r.r suffix4738 = some suffix4739 := by decide +kernel

private theorem ok_root_1_4_11_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.r.l suffix4739 = some suffix4746 := by decide +kernel

private theorem ok_root_1_4_11_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.r.r suffix4746 = some suffix4746 := by decide +kernel

private theorem ok_root_1_4_11_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.r.l suffix4746 = some suffix4767 := by decide +kernel

private theorem ok_root_1_4_11_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.r.r suffix4767 = some suffix4768 := by decide +kernel

private theorem ok_root_1_4_11_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.r.l suffix4768 = some suffix4769 := by decide +kernel

private theorem ok_root_1_4_11_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.r.r suffix4769 = some suffix4769 := by decide +kernel

private theorem ok_root_1_4_11_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.r.l suffix4769 = some suffix4790 := by decide +kernel

private theorem ok_root_1_4_11_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.r.r suffix4790 = some suffix4791 := by decide +kernel

private theorem ok_root_1_4_11_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.r.l suffix4791 = some suffix4793 := by decide +kernel

private theorem ok_root_1_4_11_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.r.r suffix4793 = some suffix4793 := by decide +kernel

private theorem ok_root_1_4_11_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.r.l suffix4793 = some suffix4808 := by decide +kernel

private theorem ok_root_1_4_11_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.r.r suffix4808 = some suffix4809 := by decide +kernel

private theorem ok_root_1_4_11_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.r.l suffix4809 = some suffix4834 := by decide +kernel

private theorem ok_root_1_4_11_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.r.r suffix4834 = some suffix4835 := by decide +kernel

private theorem ok_root_1_4_11_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.r.l suffix4835 = some suffix4868 := by decide +kernel

private theorem ok_root_1_4_11_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.r.r suffix4868 = some suffix4869 := by decide +kernel

private theorem ok_root_1_4_11_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.r.l suffix4869 = some suffix4870 := by decide +kernel

private theorem ok_root_1_4_11_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.r.r suffix4870 = some suffix4871 := by decide +kernel

private theorem ok_root_1_4_11_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.r.l suffix4871 = some suffix4904 := by decide +kernel

private theorem ok_root_1_4_11_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.r.r suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_1_4_11_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.r.l suffix4905 = some suffix4918 := by decide +kernel

private theorem ok_root_1_4_11_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.r.r suffix4918 = some suffix4918 := by decide +kernel

private theorem ok_root_1_4_11_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.r.l suffix4918 = some suffix4951 := by decide +kernel

private theorem ok_root_1_4_11_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.r.r suffix4951 = some suffix4960 := by decide +kernel

private theorem ok_root_1_4_11_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.r.l suffix4960 = some suffix4961 := by decide +kernel

private theorem ok_root_1_4_11_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.r.r suffix4961 = some suffix4961 := by decide +kernel

private theorem ok_root_1_4_11_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.r.l suffix4961 = some suffix4993 := by decide +kernel

private theorem ok_root_1_4_11_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.r.r suffix4993 = some suffix4994 := by decide +kernel

private theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.r T4_4.l T5_11.r suffix4692 = some suffix4994 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.l T5_11.r suffix4693 = some suffix4994
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4768)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_1_4_11_b21_b0
            · exact ok_root_1_4_11_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4738)
            · exact ok_root_1_4_11_b21_b2
            · exact ok_root_1_4_11_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
            · exact ok_root_1_4_11_b21_b4
            · exact ok_root_1_4_11_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_1_4_11_b21_b6
            · exact ok_root_1_4_11_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_1_4_11_b21_b8
            · exact ok_root_1_4_11_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4790)
            · exact ok_root_1_4_11_b21_b10
            · exact ok_root_1_4_11_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4793)
            · exact ok_root_1_4_11_b21_b12
            · exact ok_root_1_4_11_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
            · exact ok_root_1_4_11_b21_b14
            · exact ok_root_1_4_11_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4834)
            · exact ok_root_1_4_11_b21_b16
            · exact ok_root_1_4_11_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
            · exact ok_root_1_4_11_b21_b18
            · exact ok_root_1_4_11_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4870)
            · exact ok_root_1_4_11_b21_b20
            · exact ok_root_1_4_11_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_1_4_11_b21_b22
            · exact ok_root_1_4_11_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
            · exact ok_root_1_4_11_b21_b24
            · exact ok_root_1_4_11_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
            · exact ok_root_1_4_11_b21_b26
            · exact ok_root_1_4_11_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
            · exact ok_root_1_4_11_b21_b28
            · exact ok_root_1_4_11_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
            · exact ok_root_1_4_11_b21_b30
            · exact ok_root_1_4_11_b21_b31

private theorem ok_root_1_4_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix4995 = some suffix5028 := by decide +kernel

private theorem ok_root_1_4_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix5028 = some suffix5061 := by decide +kernel

private theorem ok_root_1_4_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_1_4_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_1_4_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix5063 = some suffix5064 := by decide +kernel

private theorem ok_root_1_4_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix5064 = some suffix5092 := by decide +kernel

private theorem ok_root_1_4_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix5092 = some suffix5093 := by decide +kernel

private theorem ok_root_1_4_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_1_4_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix5094 = some suffix5127 := by decide +kernel

private theorem ok_root_1_4_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix5127 = some suffix5160 := by decide +kernel

private theorem ok_root_1_4_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix5160 = some suffix5161 := by decide +kernel

private theorem ok_root_1_4_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix5161 = some suffix5162 := by decide +kernel

private theorem ok_root_1_4_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix5162 = some suffix5163 := by decide +kernel

private theorem ok_root_1_4_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix5163 = some suffix5193 := by decide +kernel

private theorem ok_root_1_4_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix5193 = some suffix5194 := by decide +kernel

private theorem ok_root_1_4_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix5194 = some suffix5195 := by decide +kernel

private theorem ok_root_1_4_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix5195 = some suffix5228 := by decide +kernel

private theorem ok_root_1_4_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix5228 = some suffix5261 := by decide +kernel

private theorem ok_root_1_4_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix5261 = some suffix5293 := by decide +kernel

private theorem ok_root_1_4_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix5293 = some suffix5326 := by decide +kernel

private theorem ok_root_1_4_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix5326 = some suffix5359 := by decide +kernel

private theorem ok_root_1_4_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix5359 = some suffix5392 := by decide +kernel

private theorem ok_root_1_4_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix5392 = some suffix5393 := by decide +kernel

private theorem ok_root_1_4_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix5393 = some suffix5394 := by decide +kernel

private theorem ok_root_1_4_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix5394 = some suffix5427 := by decide +kernel

private theorem ok_root_1_4_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix5427 = some suffix5460 := by decide +kernel

private theorem ok_root_1_4_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix5460 = some suffix5493 := by decide +kernel

private theorem ok_root_1_4_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix5493 = some suffix5526 := by decide +kernel

private theorem ok_root_1_4_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix5526 = some suffix5559 := by decide +kernel

private theorem ok_root_1_4_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix5559 = some suffix5592 := by decide +kernel

private theorem ok_root_1_4_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix5592 = some suffix5593 := by decide +kernel

private theorem ok_root_1_4_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix5593 = some suffix5594 := by decide +kernel

private theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_11.l suffix4994 = some suffix5594 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.r T5_11.l suffix4995 = some suffix5594
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5195)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
            · exact ok_root_1_4_11_b22_b0
            · exact ok_root_1_4_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_1_4_11_b22_b2
            · exact ok_root_1_4_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_1_4_11_b22_b4
            · exact ok_root_1_4_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
            · exact ok_root_1_4_11_b22_b6
            · exact ok_root_1_4_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5127)
            · exact ok_root_1_4_11_b22_b8
            · exact ok_root_1_4_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5161)
            · exact ok_root_1_4_11_b22_b10
            · exact ok_root_1_4_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_1_4_11_b22_b12
            · exact ok_root_1_4_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
            · exact ok_root_1_4_11_b22_b14
            · exact ok_root_1_4_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_1_4_11_b22_b16
            · exact ok_root_1_4_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_1_4_11_b22_b18
            · exact ok_root_1_4_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_1_4_11_b22_b20
            · exact ok_root_1_4_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_1_4_11_b22_b22
            · exact ok_root_1_4_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
            · exact ok_root_1_4_11_b22_b24
            · exact ok_root_1_4_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
            · exact ok_root_1_4_11_b22_b26
            · exact ok_root_1_4_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5559)
            · exact ok_root_1_4_11_b22_b28
            · exact ok_root_1_4_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_1_4_11_b22_b30
            · exact ok_root_1_4_11_b22_b31

private theorem ok_root_1_4_11_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix5595 = some suffix5615 := by decide +kernel

private theorem ok_root_1_4_11_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix5615 = some suffix5616 := by decide +kernel

private theorem ok_root_1_4_11_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix5616 = some suffix5617 := by decide +kernel

private theorem ok_root_1_4_11_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix5617 = some suffix5617 := by decide +kernel

private theorem ok_root_1_4_11_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix5617 = some suffix5618 := by decide +kernel

private theorem ok_root_1_4_11_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix5618 = some suffix5619 := by decide +kernel

private theorem ok_root_1_4_11_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l suffix5619 = some suffix5620 := by decide +kernel

private theorem ok_root_1_4_11_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r suffix5620 = some suffix5620 := by decide +kernel

private theorem ok_root_1_4_11_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l suffix5620 = some suffix5639 := by decide +kernel

private theorem ok_root_1_4_11_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r suffix5639 = some suffix5640 := by decide +kernel

private theorem ok_root_1_4_11_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l suffix5640 = some suffix5641 := by decide +kernel

private theorem ok_root_1_4_11_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r suffix5641 = some suffix5641 := by decide +kernel

private theorem ok_root_1_4_11_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l suffix5641 = some suffix5642 := by decide +kernel

private theorem ok_root_1_4_11_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r suffix5642 = some suffix5643 := by decide +kernel

private theorem ok_root_1_4_11_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l suffix5643 = some suffix5644 := by decide +kernel

private theorem ok_root_1_4_11_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r suffix5644 = some suffix5644 := by decide +kernel

private theorem ok_root_1_4_11_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix5644 = some suffix5677 := by decide +kernel

private theorem ok_root_1_4_11_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix5677 = some suffix5698 := by decide +kernel

private theorem ok_root_1_4_11_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix5698 = some suffix5725 := by decide +kernel

private theorem ok_root_1_4_11_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix5725 = some suffix5726 := by decide +kernel

private theorem ok_root_1_4_11_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix5726 = some suffix5758 := by decide +kernel

private theorem ok_root_1_4_11_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix5758 = some suffix5759 := by decide +kernel

private theorem ok_root_1_4_11_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l suffix5759 = some suffix5760 := by decide +kernel

private theorem ok_root_1_4_11_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r suffix5760 = some suffix5761 := by decide +kernel

private theorem ok_root_1_4_11_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l suffix5761 = some suffix5794 := by decide +kernel

private theorem ok_root_1_4_11_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r suffix5794 = some suffix5811 := by decide +kernel

private theorem ok_root_1_4_11_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l suffix5811 = some suffix5842 := by decide +kernel

private theorem ok_root_1_4_11_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r suffix5842 = some suffix5849 := by decide +kernel

private theorem ok_root_1_4_11_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l suffix5849 = some suffix5882 := by decide +kernel

private theorem ok_root_1_4_11_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r suffix5882 = some suffix5901 := by decide +kernel

private theorem ok_root_1_4_11_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l suffix5901 = some suffix5902 := by decide +kernel

private theorem ok_root_1_4_11_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_8.r.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r suffix5902 = some suffix5903 := by decide +kernel

private theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.l T3_1.r T4_4.r T5_11.r suffix5594 = some suffix5903 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.r T4_4.r T5_11.r suffix5595 = some suffix5903
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5644)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5620)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5615)
            · exact ok_root_1_4_11_b23_b0
            · exact ok_root_1_4_11_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5617)
            · exact ok_root_1_4_11_b23_b2
            · exact ok_root_1_4_11_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5618)
            · exact ok_root_1_4_11_b23_b4
            · exact ok_root_1_4_11_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5620)
            · exact ok_root_1_4_11_b23_b6
            · exact ok_root_1_4_11_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5639)
            · exact ok_root_1_4_11_b23_b8
            · exact ok_root_1_4_11_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5641)
            · exact ok_root_1_4_11_b23_b10
            · exact ok_root_1_4_11_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5642)
            · exact ok_root_1_4_11_b23_b12
            · exact ok_root_1_4_11_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5644)
            · exact ok_root_1_4_11_b23_b14
            · exact ok_root_1_4_11_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_1_4_11_b23_b16
            · exact ok_root_1_4_11_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
            · exact ok_root_1_4_11_b23_b18
            · exact ok_root_1_4_11_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5758)
            · exact ok_root_1_4_11_b23_b20
            · exact ok_root_1_4_11_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
            · exact ok_root_1_4_11_b23_b22
            · exact ok_root_1_4_11_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5794)
            · exact ok_root_1_4_11_b23_b24
            · exact ok_root_1_4_11_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5842)
            · exact ok_root_1_4_11_b23_b26
            · exact ok_root_1_4_11_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5882)
            · exact ok_root_1_4_11_b23_b28
            · exact ok_root_1_4_11_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
            · exact ok_root_1_4_11_b23_b30
            · exact ok_root_1_4_11_b23_b31

private theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.l suffix5903 = some suffix6036 := by decide +kernel

private theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.l T5_11.r suffix6036 = some suffix6045 := by decide +kernel

private theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.l suffix6045 = some suffix6203 := by decide +kernel

private theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.l T4_4.r T5_11.r suffix6203 = some suffix6224 := by decide +kernel

private theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.l suffix6224 = some suffix6463 := by decide +kernel

private theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.l T5_11.r suffix6463 = some suffix6500 := by decide +kernel

private theorem ok_root_1_4_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix6501 = some suffix6530 := by decide +kernel

private theorem ok_root_1_4_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix6530 = some suffix6553 := by decide +kernel

private theorem ok_root_1_4_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix6553 = some suffix6554 := by decide +kernel

private theorem ok_root_1_4_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix6554 = some suffix6555 := by decide +kernel

private theorem ok_root_1_4_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix6555 = some suffix6556 := by decide +kernel

private theorem ok_root_1_4_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix6556 = some suffix6557 := by decide +kernel

private theorem ok_root_1_4_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix6557 = some suffix6558 := by decide +kernel

private theorem ok_root_1_4_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_1_4_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_1_4_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix6560 = some suffix6561 := by decide +kernel

private theorem ok_root_1_4_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix6561 = some suffix6562 := by decide +kernel

private theorem ok_root_1_4_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix6562 = some suffix6563 := by decide +kernel

private theorem ok_root_1_4_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix6563 = some suffix6564 := by decide +kernel

private theorem ok_root_1_4_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix6564 = some suffix6565 := by decide +kernel

private theorem ok_root_1_4_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix6565 = some suffix6565 := by decide +kernel

private theorem ok_root_1_4_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix6565 = some suffix6566 := by decide +kernel

private theorem ok_root_1_4_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix6566 = some suffix6599 := by decide +kernel

private theorem ok_root_1_4_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix6599 = some suffix6632 := by decide +kernel

private theorem ok_root_1_4_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix6632 = some suffix6659 := by decide +kernel

private theorem ok_root_1_4_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix6659 = some suffix6692 := by decide +kernel

private theorem ok_root_1_4_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix6692 = some suffix6724 := by decide +kernel

private theorem ok_root_1_4_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix6724 = some suffix6757 := by decide +kernel

private theorem ok_root_1_4_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix6757 = some suffix6758 := by decide +kernel

private theorem ok_root_1_4_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix6758 = some suffix6759 := by decide +kernel

private theorem ok_root_1_4_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix6759 = some suffix6783 := by decide +kernel

private theorem ok_root_1_4_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix6783 = some suffix6804 := by decide +kernel

private theorem ok_root_1_4_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix6804 = some suffix6805 := by decide +kernel

private theorem ok_root_1_4_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix6805 = some suffix6806 := by decide +kernel

private theorem ok_root_1_4_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix6806 = some suffix6807 := by decide +kernel

private theorem ok_root_1_4_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix6807 = some suffix6820 := by decide +kernel

private theorem ok_root_1_4_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix6820 = some suffix6821 := by decide +kernel

private theorem ok_root_1_4_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_8.r.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix6821 = some suffix6822 := by decide +kernel

private theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6500 = some suffix6822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6501 = some suffix6822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
            · exact ok_root_1_4_11_b30_b0
            · exact ok_root_1_4_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6554)
            · exact ok_root_1_4_11_b30_b2
            · exact ok_root_1_4_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
            · exact ok_root_1_4_11_b30_b4
            · exact ok_root_1_4_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
            · exact ok_root_1_4_11_b30_b6
            · exact ok_root_1_4_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
            · exact ok_root_1_4_11_b30_b8
            · exact ok_root_1_4_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_1_4_11_b30_b10
            · exact ok_root_1_4_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
            · exact ok_root_1_4_11_b30_b12
            · exact ok_root_1_4_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_1_4_11_b30_b14
            · exact ok_root_1_4_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
            · exact ok_root_1_4_11_b30_b16
            · exact ok_root_1_4_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6659)
            · exact ok_root_1_4_11_b30_b18
            · exact ok_root_1_4_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
            · exact ok_root_1_4_11_b30_b20
            · exact ok_root_1_4_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_1_4_11_b30_b22
            · exact ok_root_1_4_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_1_4_11_b30_b24
            · exact ok_root_1_4_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
            · exact ok_root_1_4_11_b30_b26
            · exact ok_root_1_4_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_1_4_11_b30_b28
            · exact ok_root_1_4_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6821)
            · exact ok_root_1_4_11_b30_b30
            · exact ok_root_1_4_11_b30_b31

private theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_8.r T2_2.r T3_1.r T4_4.r T5_11.r suffix6822 = some suffix6938 := by decide +kernel

private theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_8 T2_2 T3_1 T4_4 T5_11 suffix2175 = some suffix6938 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_1 T4_4 T5_11 suffix2176 = some suffix6938
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2323)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2573)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3106)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5594)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

private theorem ok_root_1_4 : run_root_1 T4_4 suffix324 = some suffix6938 := by
  have h12 : allH [] run_root_1_4 suffix6938 = some suffix6938 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

private theorem ok_root_1_5 : run_root_1 T4_5 suffix6938 = some suffix6989 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix6989 = some suffix6991 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix6991 = some suffix6992 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix6992 = some suffix6994 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix6994 = some suffix6997 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix6997 = some suffix6998 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix6998 = some suffix6998 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix46 = some suffix6998 := by
  have h12 : allH [] run_root_1 suffix6998 = some suffix6998 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add v.v) T1_8 T2_2 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix6998 = some suffix6999 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix6999 = some suffix7000 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix7000 = some suffix7000 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix7000 = some suffix7009 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix7009 = some suffix7120 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix7120 = some suffix7127 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix7127 = some suffix7127 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix7127 = some suffix7127 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix7127 = some suffix7128 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix7128 = some suffix7166 := by decide +kernel

private noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_2 T3_2 T4_10 v

private theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix7166 = some suffix7166 := by decide +kernel

private theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix7166 = some suffix7171 := by decide +kernel

private theorem ok_root_2_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.l suffix7172 = some suffix7173 := by decide +kernel

private theorem ok_root_2_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.l T5_9.r suffix7173 = some suffix7174 := by decide +kernel

private theorem ok_root_2_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.l suffix7174 = some suffix7174 := by decide +kernel

private theorem ok_root_2_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.l T4_10.r T5_9.r suffix7174 = some suffix7174 := by decide +kernel

private theorem ok_root_2_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.l suffix7174 = some suffix7189 := by decide +kernel

private theorem ok_root_2_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.l T5_9.r suffix7189 = some suffix7203 := by decide +kernel

private theorem ok_root_2_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.l suffix7203 = some suffix7204 := by decide +kernel

private theorem ok_root_2_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_2.r T4_10.r T5_9.r suffix7204 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.l suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.l T5_9.r suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.l suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.l T4_10.r T5_9.r suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.l suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.l T5_9.r suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.l suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_2.r T4_10.r T5_9.r suffix7206 = some suffix7206 := by decide +kernel

private theorem ok_root_2_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.l suffix7206 = some suffix7207 := by decide +kernel

private theorem ok_root_2_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.l T5_9.r suffix7207 = some suffix7208 := by decide +kernel

private theorem ok_root_2_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.l suffix7208 = some suffix7209 := by decide +kernel

private theorem ok_root_2_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.l T4_10.r T5_9.r suffix7209 = some suffix7209 := by decide +kernel

private theorem ok_root_2_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.l suffix7209 = some suffix7353 := by decide +kernel

private theorem ok_root_2_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.l T5_9.r suffix7353 = some suffix7482 := by decide +kernel

private theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.l suffix7482 = some suffix7518 := by decide +kernel

private theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_2.r T4_10.r T5_9.r suffix7518 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.l suffix7563 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.l T5_9.r suffix7563 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.l suffix7563 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.l T4_10.r T5_9.r suffix7563 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.l suffix7563 = some suffix7563 := by decide +kernel

private theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.l T5_9.r suffix7563 = some suffix7564 := by decide +kernel

private theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.l suffix7564 = some suffix7564 := by decide +kernel

private theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_2.r T4_10.r T5_9.r suffix7564 = some suffix7564 := by decide +kernel

private theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_8 T2_2 T3_2 T4_10 T5_9 suffix7171 = some suffix7564 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_2 T4_10 T5_9 suffix7172 = some suffix7564
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7189)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7209)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7353)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7518)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

private theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix7564 = some suffix7568 := by decide +kernel

private theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix7568 = some suffix7568 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix7166 = some suffix7568 := by
  have h12 : allH [] run_root_2_10 suffix7568 = some suffix7568 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

private theorem ok_root_2_11 : run_root_2 T4_11 suffix7568 = some suffix7570 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix6998 = some suffix7570 := by
  have h12 : allH [] run_root_2 suffix7570 = some suffix7570 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_3.v).add v.v) T1_8 T2_2 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix7570 = some suffix7572 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix7572 = some suffix7574 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix7574 = some suffix7575 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix7575 = some suffix7575 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix7575 = some suffix7578 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix7578 = some suffix7579 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix7579 = some suffix7579 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix7579 = some suffix7579 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix7579 = some suffix7579 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix7579 = some suffix7619 := by decide +kernel

private noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_3.v).add T4_10.v).add v.v) T1_8 T2_2 T3_3 T4_10 v

private theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix7619 = some suffix7620 := by decide +kernel

private theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix7620 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix7621 = some suffix7621 := by decide +kernel

private theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix7621 = some suffix7626 := by decide +kernel

private theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.l suffix7627 = some suffix7639 := by decide +kernel

private theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.l T5_9.r suffix7639 = some suffix7677 := by decide +kernel

private theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.l suffix7677 = some suffix7678 := by decide +kernel

private theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.l T4_10.r T5_9.r suffix7678 = some suffix7683 := by decide +kernel

private theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.l suffix7683 = some suffix7685 := by decide +kernel

private theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.l T5_9.r suffix7685 = some suffix7690 := by decide +kernel

private theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.l suffix7690 = some suffix7690 := by decide +kernel

private theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.l T3_3.r T4_10.r T5_9.r suffix7690 = some suffix7691 := by decide +kernel

private theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.l suffix7691 = some suffix7691 := by decide +kernel

private theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.l T5_9.r suffix7691 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.l suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.l T4_10.r T5_9.r suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.l suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.l T5_9.r suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.l suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.l T2_2.r T3_3.r T4_10.r T5_9.r suffix7692 = some suffix7692 := by decide +kernel

private theorem ok_root_3_10_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix7693 = some suffix7694 := by decide +kernel

private theorem ok_root_3_10_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix7694 = some suffix7727 := by decide +kernel

private theorem ok_root_3_10_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix7727 = some suffix7728 := by decide +kernel

private theorem ok_root_3_10_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix7728 = some suffix7761 := by decide +kernel

private theorem ok_root_3_10_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix7761 = some suffix7762 := by decide +kernel

private theorem ok_root_3_10_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.r suffix7762 = some suffix7787 := by decide +kernel

private theorem ok_root_3_10_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.l suffix7787 = some suffix7788 := by decide +kernel

private theorem ok_root_3_10_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.r suffix7788 = some suffix7819 := by decide +kernel

private theorem ok_root_3_10_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.l suffix7819 = some suffix7819 := by decide +kernel

private theorem ok_root_3_10_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.r suffix7819 = some suffix7820 := by decide +kernel

private theorem ok_root_3_10_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.l suffix7820 = some suffix7820 := by decide +kernel

private theorem ok_root_3_10_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.r suffix7820 = some suffix7821 := by decide +kernel

private theorem ok_root_3_10_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.l suffix7821 = some suffix7821 := by decide +kernel

private theorem ok_root_3_10_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.r suffix7821 = some suffix7822 := by decide +kernel

private theorem ok_root_3_10_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.l suffix7822 = some suffix7822 := by decide +kernel

private theorem ok_root_3_10_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix7822 = some suffix7823 := by decide +kernel

private theorem ok_root_3_10_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.l suffix7823 = some suffix7824 := by decide +kernel

private theorem ok_root_3_10_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.l.r suffix7824 = some suffix7857 := by decide +kernel

private theorem ok_root_3_10_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.l suffix7857 = some suffix7858 := by decide +kernel

private theorem ok_root_3_10_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.l.r suffix7858 = some suffix7891 := by decide +kernel

private theorem ok_root_3_10_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.l suffix7891 = some suffix7892 := by decide +kernel

private theorem ok_root_3_10_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.l.r suffix7892 = some suffix7923 := by decide +kernel

private theorem ok_root_3_10_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.l suffix7923 = some suffix7924 := by decide +kernel

private theorem ok_root_3_10_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_9.l.r suffix7924 = some suffix7957 := by decide +kernel

private theorem ok_root_3_10_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.l suffix7957 = some suffix7957 := by decide +kernel

private theorem ok_root_3_10_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_9.l.r suffix7957 = some suffix7958 := by decide +kernel

private theorem ok_root_3_10_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.l suffix7958 = some suffix7959 := by decide +kernel

private theorem ok_root_3_10_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_9.l.r suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_3_10_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.l suffix7960 = some suffix7960 := by decide +kernel

private theorem ok_root_3_10_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_9.l.r suffix7960 = some suffix7961 := by decide +kernel

private theorem ok_root_3_10_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.l suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_3_10_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_9.l.r suffix7962 = some suffix7963 := by decide +kernel

private theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_3.l T4_10.l T5_9.l suffix7692 = some suffix7963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_3.l T4_10.l T5_9.l suffix7693 = some suffix7963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7823)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7694)
            · exact ok_root_3_10_9_b16_b0
            · exact ok_root_3_10_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
            · exact ok_root_3_10_9_b16_b2
            · exact ok_root_3_10_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_3_10_9_b16_b4
            · exact ok_root_3_10_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_3_10_9_b16_b6
            · exact ok_root_3_10_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7819)
            · exact ok_root_3_10_9_b16_b8
            · exact ok_root_3_10_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7820)
            · exact ok_root_3_10_9_b16_b10
            · exact ok_root_3_10_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7821)
            · exact ok_root_3_10_9_b16_b12
            · exact ok_root_3_10_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_3_10_9_b16_b14
            · exact ok_root_3_10_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7824)
            · exact ok_root_3_10_9_b16_b16
            · exact ok_root_3_10_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_3_10_9_b16_b18
            · exact ok_root_3_10_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_3_10_9_b16_b20
            · exact ok_root_3_10_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_3_10_9_b16_b22
            · exact ok_root_3_10_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_3_10_9_b16_b24
            · exact ok_root_3_10_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
            · exact ok_root_3_10_9_b16_b26
            · exact ok_root_3_10_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
            · exact ok_root_3_10_9_b16_b28
            · exact ok_root_3_10_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_3_10_9_b16_b30
            · exact ok_root_3_10_9_b16_b31

private theorem ok_root_3_10_9_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.r.l suffix7964 = some suffix7997 := by decide +kernel

private theorem ok_root_3_10_9_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.l T5_9.r.r suffix7997 = some suffix7998 := by decide +kernel

private theorem ok_root_3_10_9_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.r.l suffix7998 = some suffix8031 := by decide +kernel

private theorem ok_root_3_10_9_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.l.r T5_9.r.r suffix8031 = some suffix8060 := by decide +kernel

private theorem ok_root_3_10_9_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.r.l suffix8060 = some suffix8093 := by decide +kernel

private theorem ok_root_3_10_9_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.l T5_9.r.r suffix8093 = some suffix8094 := by decide +kernel

private theorem ok_root_3_10_9_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.r.l suffix8094 = some suffix8127 := by decide +kernel

private theorem ok_root_3_10_9_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.l.r T5_9.r.r suffix8127 = some suffix8160 := by decide +kernel

private theorem ok_root_3_10_9_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.r.l suffix8160 = some suffix8161 := by decide +kernel

private theorem ok_root_3_10_9_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.l T5_9.r.r suffix8161 = some suffix8162 := by decide +kernel

private theorem ok_root_3_10_9_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.r.l suffix8162 = some suffix8163 := by decide +kernel

private theorem ok_root_3_10_9_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.l.r T5_9.r.r suffix8163 = some suffix8164 := by decide +kernel

private theorem ok_root_3_10_9_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.r.l suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_3_10_9_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.l T5_9.r.r suffix8165 = some suffix8166 := by decide +kernel

private theorem ok_root_3_10_9_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.r.l suffix8166 = some suffix8167 := by decide +kernel

private theorem ok_root_3_10_9_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.l.r T5_9.r.r suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_3_10_9_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.r.l suffix8168 = some suffix8199 := by decide +kernel

private theorem ok_root_3_10_9_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.l T5_9.r.r suffix8199 = some suffix8200 := by decide +kernel

private theorem ok_root_3_10_9_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.r.l suffix8200 = some suffix8233 := by decide +kernel

private theorem ok_root_3_10_9_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.l.r T5_9.r.r suffix8233 = some suffix8264 := by decide +kernel

private theorem ok_root_3_10_9_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.r.l suffix8264 = some suffix8297 := by decide +kernel

private theorem ok_root_3_10_9_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.l T5_9.r.r suffix8297 = some suffix8298 := by decide +kernel

private theorem ok_root_3_10_9_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_9.r.l suffix8298 = some suffix8331 := by decide +kernel

private theorem ok_root_3_10_9_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.l.r T5_9.r.r suffix8331 = some suffix8364 := by decide +kernel

private theorem ok_root_3_10_9_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_9.r.l suffix8364 = some suffix8365 := by decide +kernel

private theorem ok_root_3_10_9_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.l T5_9.r.r suffix8365 = some suffix8366 := by decide +kernel

private theorem ok_root_3_10_9_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_9.r.l suffix8366 = some suffix8367 := by decide +kernel

private theorem ok_root_3_10_9_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.l.r T5_9.r.r suffix8367 = some suffix8368 := by decide +kernel

private theorem ok_root_3_10_9_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_9.r.l suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_3_10_9_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.l T5_9.r.r suffix8369 = some suffix8370 := by decide +kernel

private theorem ok_root_3_10_9_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_9.r.l suffix8370 = some suffix8401 := by decide +kernel

private theorem ok_root_3_10_9_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.l.r T5_9.r.r suffix8401 = some suffix8426 := by decide +kernel

private theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_3.l T4_10.l T5_9.r suffix7963 = some suffix8426 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_3.l T4_10.l T5_9.r suffix7964 = some suffix8426
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8160)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
            · exact ok_root_3_10_9_b17_b0
            · exact ok_root_3_10_9_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
            · exact ok_root_3_10_9_b17_b2
            · exact ok_root_3_10_9_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8093)
            · exact ok_root_3_10_9_b17_b4
            · exact ok_root_3_10_9_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8127)
            · exact ok_root_3_10_9_b17_b6
            · exact ok_root_3_10_9_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
            · exact ok_root_3_10_9_b17_b8
            · exact ok_root_3_10_9_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8163)
            · exact ok_root_3_10_9_b17_b10
            · exact ok_root_3_10_9_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_3_10_9_b17_b12
            · exact ok_root_3_10_9_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
            · exact ok_root_3_10_9_b17_b14
            · exact ok_root_3_10_9_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
            · exact ok_root_3_10_9_b17_b16
            · exact ok_root_3_10_9_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
            · exact ok_root_3_10_9_b17_b18
            · exact ok_root_3_10_9_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
            · exact ok_root_3_10_9_b17_b20
            · exact ok_root_3_10_9_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
            · exact ok_root_3_10_9_b17_b22
            · exact ok_root_3_10_9_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8365)
            · exact ok_root_3_10_9_b17_b24
            · exact ok_root_3_10_9_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
            · exact ok_root_3_10_9_b17_b26
            · exact ok_root_3_10_9_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
            · exact ok_root_3_10_9_b17_b28
            · exact ok_root_3_10_9_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8401)
            · exact ok_root_3_10_9_b17_b30
            · exact ok_root_3_10_9_b17_b31

private theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_3.l T4_10.r T5_9.l suffix8426 = some suffix8580 := by decide +kernel

private theorem ok_root_3_10_9_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix8581 = some suffix8601 := by decide +kernel

private theorem ok_root_3_10_9_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix8601 = some suffix8602 := by decide +kernel

private theorem ok_root_3_10_9_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix8602 = some suffix8603 := by decide +kernel

private theorem ok_root_3_10_9_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix8603 = some suffix8604 := by decide +kernel

private theorem ok_root_3_10_9_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix8604 = some suffix8631 := by decide +kernel

private theorem ok_root_3_10_9_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix8631 = some suffix8648 := by decide +kernel

private theorem ok_root_3_10_9_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix8648 = some suffix8649 := by decide +kernel

private theorem ok_root_3_10_9_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix8649 = some suffix8650 := by decide +kernel

private theorem ok_root_3_10_9_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix8650 = some suffix8651 := by decide +kernel

private theorem ok_root_3_10_9_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix8651 = some suffix8652 := by decide +kernel

private theorem ok_root_3_10_9_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix8652 = some suffix8652 := by decide +kernel

private theorem ok_root_3_10_9_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix8652 = some suffix8652 := by decide +kernel

private theorem ok_root_3_10_9_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix8652 = some suffix8653 := by decide +kernel

private theorem ok_root_3_10_9_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix8653 = some suffix8654 := by decide +kernel

private theorem ok_root_3_10_9_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix8654 = some suffix8654 := by decide +kernel

private theorem ok_root_3_10_9_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix8654 = some suffix8654 := by decide +kernel

private theorem ok_root_3_10_9_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix8654 = some suffix8687 := by decide +kernel

private theorem ok_root_3_10_9_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix8687 = some suffix8714 := by decide +kernel

private theorem ok_root_3_10_9_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix8714 = some suffix8730 := by decide +kernel

private theorem ok_root_3_10_9_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix8730 = some suffix8735 := by decide +kernel

private theorem ok_root_3_10_9_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix8735 = some suffix8768 := by decide +kernel

private theorem ok_root_3_10_9_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix8768 = some suffix8801 := by decide +kernel

private theorem ok_root_3_10_9_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix8801 = some suffix8826 := by decide +kernel

private theorem ok_root_3_10_9_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix8826 = some suffix8841 := by decide +kernel

private theorem ok_root_3_10_9_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix8841 = some suffix8855 := by decide +kernel

private theorem ok_root_3_10_9_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix8855 = some suffix8861 := by decide +kernel

private theorem ok_root_3_10_9_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix8861 = some suffix8862 := by decide +kernel

private theorem ok_root_3_10_9_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix8862 = some suffix8863 := by decide +kernel

private theorem ok_root_3_10_9_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix8863 = some suffix8888 := by decide +kernel

private theorem ok_root_3_10_9_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix8888 = some suffix8905 := by decide +kernel

private theorem ok_root_3_10_9_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix8905 = some suffix8906 := by decide +kernel

private theorem ok_root_3_10_9_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_8.r.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix8906 = some suffix8908 := by decide +kernel

private theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_3.l T4_10.r T5_9.r suffix8580 = some suffix8908 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_3.l T4_10.r T5_9.r suffix8581 = some suffix8908
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8601)
            · exact ok_root_3_10_9_b19_b0
            · exact ok_root_3_10_9_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8603)
            · exact ok_root_3_10_9_b19_b2
            · exact ok_root_3_10_9_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8631)
            · exact ok_root_3_10_9_b19_b4
            · exact ok_root_3_10_9_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
            · exact ok_root_3_10_9_b19_b6
            · exact ok_root_3_10_9_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8651)
            · exact ok_root_3_10_9_b19_b8
            · exact ok_root_3_10_9_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_3_10_9_b19_b10
            · exact ok_root_3_10_9_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
            · exact ok_root_3_10_9_b19_b12
            · exact ok_root_3_10_9_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
            · exact ok_root_3_10_9_b19_b14
            · exact ok_root_3_10_9_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
            · exact ok_root_3_10_9_b19_b16
            · exact ok_root_3_10_9_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8730)
            · exact ok_root_3_10_9_b19_b18
            · exact ok_root_3_10_9_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8768)
            · exact ok_root_3_10_9_b19_b20
            · exact ok_root_3_10_9_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8826)
            · exact ok_root_3_10_9_b19_b22
            · exact ok_root_3_10_9_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8855)
            · exact ok_root_3_10_9_b19_b24
            · exact ok_root_3_10_9_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
            · exact ok_root_3_10_9_b19_b26
            · exact ok_root_3_10_9_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8888)
            · exact ok_root_3_10_9_b19_b28
            · exact ok_root_3_10_9_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_3_10_9_b19_b30
            · exact ok_root_3_10_9_b19_b31

private theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.l T3_3.r T4_10.l T5_9.l suffix8908 = some suffix8979 := by decide +kernel

private theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.l T3_3.r T4_10.l T5_9.r suffix8979 = some suffix9141 := by decide +kernel

private theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.l T3_3.r T4_10.r T5_9.l suffix9141 = some suffix9175 := by decide +kernel

private theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.l T3_3.r T4_10.r T5_9.r suffix9175 = some suffix9344 := by decide +kernel

private theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_3.l T4_10.l T5_9.l suffix9344 = some suffix9345 := by decide +kernel

private theorem ok_root_3_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_3.l T4_10.l T5_9.r suffix9345 = some suffix9346 := by decide +kernel

private theorem ok_root_3_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_3.l T4_10.r T5_9.l suffix9346 = some suffix9346 := by decide +kernel

private theorem ok_root_3_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_3.l T4_10.r T5_9.r suffix9346 = some suffix9349 := by decide +kernel

private theorem ok_root_3_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_8.r T2_2.r T3_3.r T4_10.l T5_9.l suffix9349 = some suffix9350 := by decide +kernel

private theorem ok_root_3_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_8.r T2_2.r T3_3.r T4_10.l T5_9.r suffix9350 = some suffix9351 := by decide +kernel

private theorem ok_root_3_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_8.r T2_2.r T3_3.r T4_10.r T5_9.l suffix9351 = some suffix9351 := by decide +kernel

private theorem ok_root_3_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_8.r T2_2.r T3_3.r T4_10.r T5_9.r suffix9351 = some suffix9355 := by decide +kernel

private theorem ok_root_3_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_3.v).add T4_10.v).add T5_9.v) T1_8 T2_2 T3_3 T4_10 T5_9 suffix7626 = some suffix9355 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_2 T3_3 T4_10 T5_9 suffix7627 = some suffix9355
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
            · exact ok_root_3_10_9_b0
            · exact ok_root_3_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
            · exact ok_root_3_10_9_b2
            · exact ok_root_3_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
            · exact ok_root_3_10_9_b4
            · exact ok_root_3_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7690)
            · exact ok_root_3_10_9_b6
            · exact ok_root_3_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_3_10_9_b8
            · exact ok_root_3_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
            · exact ok_root_3_10_9_b10
            · exact ok_root_3_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
            · exact ok_root_3_10_9_b12
            · exact ok_root_3_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
            · exact ok_root_3_10_9_b14
            · exact ok_root_3_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
            · exact ok_root_3_10_9_b16
            · exact ok_root_3_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_3_10_9_b18
            · exact ok_root_3_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
            · exact ok_root_3_10_9_b20
            · exact ok_root_3_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9175)
            · exact ok_root_3_10_9_b22
            · exact ok_root_3_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9345)
            · exact ok_root_3_10_9_b24
            · exact ok_root_3_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
            · exact ok_root_3_10_9_b26
            · exact ok_root_3_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
            · exact ok_root_3_10_9_b28
            · exact ok_root_3_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_3_10_9_b30
            · exact ok_root_3_10_9_b31

private theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix9355 = some suffix9422 := by decide +kernel

private theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix9422 = some suffix9423 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix7619 = some suffix9423 := by
  have h12 : allH [] run_root_3_10 suffix9423 = some suffix9423 := rfl
  have h11 := prepend (f := run_root_3_10) ok_root_3_10_11 h12
  have h10 := prepend (f := run_root_3_10) ok_root_3_10_10 h11
  have h9 := prepend (f := run_root_3_10) ok_root_3_10_9 h10
  have h8 := prepend (f := run_root_3_10) ok_root_3_10_8 h9
  have h7 := prepend (f := run_root_3_10) ok_root_3_10_7 h8
  have h6 := prepend (f := run_root_3_10) ok_root_3_10_6 h7
  have h5 := prepend (f := run_root_3_10) ok_root_3_10_5 h6
  have h4 := prepend (f := run_root_3_10) ok_root_3_10_4 h5
  have h3 := prepend (f := run_root_3_10) ok_root_3_10_3 h4
  have h2 := prepend (f := run_root_3_10) ok_root_3_10_2 h3
  have h1 := prepend (f := run_root_3_10) ok_root_3_10_1 h2
  have h0 := prepend (f := run_root_3_10) ok_root_3_10_0 h1
  exact h0

private theorem ok_root_3_11 : run_root_3 T4_11 suffix9423 = some suffix9431 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix7570 = some suffix9431 := by
  have h12 : allH [] run_root_3 suffix9431 = some suffix9431 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix9431 = some suffix9470 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix9470 = some suffix9493 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix9493 = some suffix9511 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix9511 = some suffix9614 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix9614 = some suffix9743 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9743 = some suffix9753 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix9753 = some suffix9754 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9754 = some suffix9756 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_2.v) T1_8 T2_2 L3 L4 L5 suffix0 = some suffix9756 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_2 L3 L4 L5 hs_8_2 = true := by
  rw [Replay08_02.original]
  exact Replay08_02.checked
#print axioms sub2_8_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
