import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_10
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_10.v).add v.v) T1_6 T2_10 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix121 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix121 = some suffix255 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix255 = some suffix265 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix265 = some suffix266 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix266 = some suffix268 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix268 = some suffix314 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add v.v) T1_6 T2_10 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix314 = some suffix316 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix316 = some suffix319 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix319 = some suffix320 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix320 = some suffix320 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix320 = some suffix320 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix320 = some suffix322 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix322 = some suffix327 := by decide +kernel

private noncomputable def run_root_7_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_7.v).add v.v) T1_6 T2_10 T3_7 T4_7 v

private theorem ok_root_7_7_0 : run_root_7_7 T5_0 suffix327 = some suffix513 := by decide +kernel

private theorem ok_root_7_7_1 : run_root_7_7 T5_1 suffix513 = some suffix615 := by decide +kernel

private theorem ok_root_7_7_2 : run_root_7_7 T5_2 suffix615 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_3 : run_root_7_7 T5_3 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_4 : run_root_7_7 T5_4 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_5 : run_root_7_7 T5_5 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_6 : run_root_7_7 T5_6 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_7 : run_root_7_7 T5_7 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_8 : run_root_7_7 T5_8 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_9 : run_root_7_7 T5_9 suffix616 = some suffix616 := by decide +kernel

private theorem ok_root_7_7_10 : run_root_7_7 T5_10 suffix616 = some suffix617 := by decide +kernel

private theorem ok_root_7_7_11 : run_root_7_7 T5_11 suffix617 = some suffix621 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix327 = some suffix621 := by
  have h12 : allH [] run_root_7_7 suffix621 = some suffix621 := rfl
  have h11 := prepend (f := run_root_7_7) ok_root_7_7_11 h12
  have h10 := prepend (f := run_root_7_7) ok_root_7_7_10 h11
  have h9 := prepend (f := run_root_7_7) ok_root_7_7_9 h10
  have h8 := prepend (f := run_root_7_7) ok_root_7_7_8 h9
  have h7 := prepend (f := run_root_7_7) ok_root_7_7_7 h8
  have h6 := prepend (f := run_root_7_7) ok_root_7_7_6 h7
  have h5 := prepend (f := run_root_7_7) ok_root_7_7_5 h6
  have h4 := prepend (f := run_root_7_7) ok_root_7_7_4 h5
  have h3 := prepend (f := run_root_7_7) ok_root_7_7_3 h4
  have h2 := prepend (f := run_root_7_7) ok_root_7_7_2 h3
  have h1 := prepend (f := run_root_7_7) ok_root_7_7_1 h2
  have h0 := prepend (f := run_root_7_7) ok_root_7_7_0 h1
  exact h0

private noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_8.v).add v.v) T1_6 T2_10 T3_7 T4_8 v

private theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.l suffix622 = some suffix623 := by decide +kernel

private theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_0.r suffix623 = some suffix744 := by decide +kernel

private theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.l suffix744 = some suffix745 := by decide +kernel

private theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_0.r suffix745 = some suffix746 := by decide +kernel

private theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.l suffix746 = some suffix747 := by decide +kernel

private theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_0.r suffix747 = some suffix882 := by decide +kernel

private theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.l suffix882 = some suffix882 := by decide +kernel

private theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_0.r suffix882 = some suffix889 := by decide +kernel

private theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.l suffix889 = some suffix890 := by decide +kernel

private theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_0.r suffix890 = some suffix899 := by decide +kernel

private theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.l suffix899 = some suffix899 := by decide +kernel

private theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_0.r suffix899 = some suffix900 := by decide +kernel

private theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.l suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_0.r suffix901 = some suffix907 := by decide +kernel

private theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.l suffix907 = some suffix907 := by decide +kernel

private theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_0.r suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.l suffix908 = some suffix925 := by decide +kernel

private theorem ok_root_7_8_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_7_8_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r suffix927 = some suffix928 := by decide +kernel

private theorem ok_root_7_8_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l suffix928 = some suffix929 := by decide +kernel

private theorem ok_root_7_8_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r suffix929 = some suffix930 := by decide +kernel

private theorem ok_root_7_8_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l suffix930 = some suffix931 := by decide +kernel

private theorem ok_root_7_8_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r suffix931 = some suffix964 := by decide +kernel

private theorem ok_root_7_8_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l suffix964 = some suffix965 := by decide +kernel

private theorem ok_root_7_8_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r suffix965 = some suffix998 := by decide +kernel

private theorem ok_root_7_8_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l suffix998 = some suffix999 := by decide +kernel

private theorem ok_root_7_8_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r suffix999 = some suffix1000 := by decide +kernel

private theorem ok_root_7_8_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_7_8_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r suffix1001 = some suffix1002 := by decide +kernel

private theorem ok_root_7_8_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l suffix1002 = some suffix1035 := by decide +kernel

private theorem ok_root_7_8_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r suffix1035 = some suffix1068 := by decide +kernel

private theorem ok_root_7_8_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l suffix1068 = some suffix1100 := by decide +kernel

private theorem ok_root_7_8_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r suffix1100 = some suffix1133 := by decide +kernel

private theorem ok_root_7_8_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.l suffix1133 = some suffix1134 := by decide +kernel

private theorem ok_root_7_8_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_0.r.r suffix1134 = some suffix1135 := by decide +kernel

private theorem ok_root_7_8_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.l suffix1135 = some suffix1136 := by decide +kernel

private theorem ok_root_7_8_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_0.r.r suffix1136 = some suffix1137 := by decide +kernel

private theorem ok_root_7_8_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.l suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_7_8_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_0.r.r suffix1138 = some suffix1171 := by decide +kernel

private theorem ok_root_7_8_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.l suffix1171 = some suffix1203 := by decide +kernel

private theorem ok_root_7_8_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_0.r.r suffix1203 = some suffix1236 := by decide +kernel

private theorem ok_root_7_8_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.l suffix1236 = some suffix1237 := by decide +kernel

private theorem ok_root_7_8_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_0.r.r suffix1237 = some suffix1238 := by decide +kernel

private theorem ok_root_7_8_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.l suffix1238 = some suffix1239 := by decide +kernel

private theorem ok_root_7_8_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_0.r.r suffix1239 = some suffix1240 := by decide +kernel

private theorem ok_root_7_8_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.l suffix1240 = some suffix1264 := by decide +kernel

private theorem ok_root_7_8_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_0.r.r suffix1264 = some suffix1297 := by decide +kernel

private theorem ok_root_7_8_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.l suffix1297 = some suffix1330 := by decide +kernel

private theorem ok_root_7_8_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_0.r.r suffix1330 = some suffix1363 := by decide +kernel

private theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.r suffix925 = some suffix1363 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.l T5_0.r suffix926 = some suffix1363
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1133)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_7_8_0_b17_b0
            · exact ok_root_7_8_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
            · exact ok_root_7_8_0_b17_b2
            · exact ok_root_7_8_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_7_8_0_b17_b4
            · exact ok_root_7_8_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
            · exact ok_root_7_8_0_b17_b6
            · exact ok_root_7_8_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_7_8_0_b17_b8
            · exact ok_root_7_8_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_7_8_0_b17_b10
            · exact ok_root_7_8_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
            · exact ok_root_7_8_0_b17_b12
            · exact ok_root_7_8_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
            · exact ok_root_7_8_0_b17_b14
            · exact ok_root_7_8_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_7_8_0_b17_b16
            · exact ok_root_7_8_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_7_8_0_b17_b18
            · exact ok_root_7_8_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_7_8_0_b17_b20
            · exact ok_root_7_8_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1203)
            · exact ok_root_7_8_0_b17_b22
            · exact ok_root_7_8_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_7_8_0_b17_b24
            · exact ok_root_7_8_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
            · exact ok_root_7_8_0_b17_b26
            · exact ok_root_7_8_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
            · exact ok_root_7_8_0_b17_b28
            · exact ok_root_7_8_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
            · exact ok_root_7_8_0_b17_b30
            · exact ok_root_7_8_0_b17_b31

private theorem ok_root_7_8_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.l T4_8.r T5_0.l suffix1363 = some suffix1364 := by decide +kernel

private theorem ok_root_7_8_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_10.l T3_7.l T4_8.r T5_0.r suffix1364 = some suffix1490 := by decide +kernel

private theorem ok_root_7_8_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.r T4_8.l T5_0.l suffix1490 = some suffix1497 := by decide +kernel

private theorem ok_root_7_8_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_0.r.l suffix1498 = some suffix1499 := by decide +kernel

private theorem ok_root_7_8_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_0.r.r suffix1499 = some suffix1532 := by decide +kernel

private theorem ok_root_7_8_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_0.r.l suffix1532 = some suffix1533 := by decide +kernel

private theorem ok_root_7_8_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_0.r.r suffix1533 = some suffix1566 := by decide +kernel

private theorem ok_root_7_8_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_0.r.l suffix1566 = some suffix1567 := by decide +kernel

private theorem ok_root_7_8_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_0.r.r suffix1567 = some suffix1586 := by decide +kernel

private theorem ok_root_7_8_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_0.r.l suffix1586 = some suffix1587 := by decide +kernel

private theorem ok_root_7_8_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_0.r.r suffix1587 = some suffix1611 := by decide +kernel

private theorem ok_root_7_8_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_0.r.l suffix1611 = some suffix1612 := by decide +kernel

private theorem ok_root_7_8_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_0.r.r suffix1612 = some suffix1645 := by decide +kernel

private theorem ok_root_7_8_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_0.r.l suffix1645 = some suffix1646 := by decide +kernel

private theorem ok_root_7_8_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_0.r.r suffix1646 = some suffix1679 := by decide +kernel

private theorem ok_root_7_8_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_0.r.l suffix1679 = some suffix1680 := by decide +kernel

private theorem ok_root_7_8_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_0.r.r suffix1680 = some suffix1691 := by decide +kernel

private theorem ok_root_7_8_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_0.r.l suffix1691 = some suffix1692 := by decide +kernel

private theorem ok_root_7_8_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_0.r.r suffix1692 = some suffix1715 := by decide +kernel

private theorem ok_root_7_8_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_0.r.l suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_7_8_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_0.r.r suffix1716 = some suffix1741 := by decide +kernel

private theorem ok_root_7_8_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_0.r.l suffix1741 = some suffix1742 := by decide +kernel

private theorem ok_root_7_8_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_0.r.r suffix1742 = some suffix1775 := by decide +kernel

private theorem ok_root_7_8_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_0.r.l suffix1775 = some suffix1775 := by decide +kernel

private theorem ok_root_7_8_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_0.r.r suffix1775 = some suffix1776 := by decide +kernel

private theorem ok_root_7_8_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_0.r.l suffix1776 = some suffix1777 := by decide +kernel

private theorem ok_root_7_8_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_0.r.r suffix1777 = some suffix1799 := by decide +kernel

private theorem ok_root_7_8_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_0.r.l suffix1799 = some suffix1810 := by decide +kernel

private theorem ok_root_7_8_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_0.r.r suffix1810 = some suffix1841 := by decide +kernel

private theorem ok_root_7_8_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_0.r.l suffix1841 = some suffix1865 := by decide +kernel

private theorem ok_root_7_8_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_0.r.r suffix1865 = some suffix1898 := by decide +kernel

private theorem ok_root_7_8_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_0.r.l suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_7_8_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_0.r.r suffix1899 = some suffix1900 := by decide +kernel

private theorem ok_root_7_8_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_0.r.l suffix1900 = some suffix1901 := by decide +kernel

private theorem ok_root_7_8_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_0.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_0.r.r suffix1901 = some suffix1926 := by decide +kernel

private theorem ok_root_7_8_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_10.l T3_7.r T4_8.l T5_0.r suffix1497 = some suffix1926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.r T4_8.l T5_0.r suffix1498 = some suffix1926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1611)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1499)
            · exact ok_root_7_8_0_b21_b0
            · exact ok_root_7_8_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1533)
            · exact ok_root_7_8_0_b21_b2
            · exact ok_root_7_8_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_7_8_0_b21_b4
            · exact ok_root_7_8_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1587)
            · exact ok_root_7_8_0_b21_b6
            · exact ok_root_7_8_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1612)
            · exact ok_root_7_8_0_b21_b8
            · exact ok_root_7_8_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
            · exact ok_root_7_8_0_b21_b10
            · exact ok_root_7_8_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1680)
            · exact ok_root_7_8_0_b21_b12
            · exact ok_root_7_8_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
            · exact ok_root_7_8_0_b21_b14
            · exact ok_root_7_8_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_7_8_0_b21_b16
            · exact ok_root_7_8_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
            · exact ok_root_7_8_0_b21_b18
            · exact ok_root_7_8_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
            · exact ok_root_7_8_0_b21_b20
            · exact ok_root_7_8_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
            · exact ok_root_7_8_0_b21_b22
            · exact ok_root_7_8_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_7_8_0_b21_b24
            · exact ok_root_7_8_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
            · exact ok_root_7_8_0_b21_b26
            · exact ok_root_7_8_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
            · exact ok_root_7_8_0_b21_b28
            · exact ok_root_7_8_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_7_8_0_b21_b30
            · exact ok_root_7_8_0_b21_b31

private theorem ok_root_7_8_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_10.l T3_7.r T4_8.r T5_0.l suffix1926 = some suffix1927 := by decide +kernel

private theorem ok_root_7_8_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_10.l T3_7.r T4_8.r T5_0.r suffix1927 = some suffix2107 := by decide +kernel

private theorem ok_root_7_8_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_0.l suffix2107 = some suffix2114 := by decide +kernel

private theorem ok_root_7_8_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_0.r suffix2114 = some suffix2250 := by decide +kernel

private theorem ok_root_7_8_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_0.l suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_7_8_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_0.r suffix2251 = some suffix2300 := by decide +kernel

private theorem ok_root_7_8_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_0.l suffix2300 = some suffix2301 := by decide +kernel

private theorem ok_root_7_8_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_0.r suffix2301 = some suffix2410 := by decide +kernel

private theorem ok_root_7_8_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_0.l suffix2410 = some suffix2411 := by decide +kernel

private theorem ok_root_7_8_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_0.r suffix2411 = some suffix2479 := by decide +kernel

private theorem ok_root_7_8_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_0.v) T1_6 T2_10 T3_7 T4_8 T5_0 suffix621 = some suffix2479 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_7 T4_8 T5_0 suffix622 = some suffix2479
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_7_8_0_b0
            · exact ok_root_7_8_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
            · exact ok_root_7_8_0_b2
            · exact ok_root_7_8_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
            · exact ok_root_7_8_0_b4
            · exact ok_root_7_8_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
            · exact ok_root_7_8_0_b6
            · exact ok_root_7_8_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_8_0_b8
            · exact ok_root_7_8_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_7_8_0_b10
            · exact ok_root_7_8_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_7_8_0_b12
            · exact ok_root_7_8_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
            · exact ok_root_7_8_0_b14
            · exact ok_root_7_8_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
            · exact ok_root_7_8_0_b16
            · exact ok_root_7_8_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
            · exact ok_root_7_8_0_b18
            · exact ok_root_7_8_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_7_8_0_b20
            · exact ok_root_7_8_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_7_8_0_b22
            · exact ok_root_7_8_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_7_8_0_b24
            · exact ok_root_7_8_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_7_8_0_b26
            · exact ok_root_7_8_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2301)
            · exact ok_root_7_8_0_b28
            · exact ok_root_7_8_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
            · exact ok_root_7_8_0_b30
            · exact ok_root_7_8_0_b31

private theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_1.l suffix2480 = some suffix2612 := by decide +kernel

private theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_10.l T3_7.l T4_8.l T5_1.r suffix2612 = some suffix2615 := by decide +kernel

private theorem ok_root_7_8_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_1.l suffix2615 = some suffix2622 := by decide +kernel

private theorem ok_root_7_8_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.l T3_7.l T4_8.r T5_1.r suffix2622 = some suffix2623 := by decide +kernel

private theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_1.l suffix2623 = some suffix2856 := by decide +kernel

private theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_10.l T3_7.r T4_8.l T5_1.r suffix2856 = some suffix2863 := by decide +kernel

private theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_1.l suffix2863 = some suffix2872 := by decide +kernel

private theorem ok_root_7_8_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.l T3_7.r T4_8.r T5_1.r suffix2872 = some suffix2873 := by decide +kernel

private theorem ok_root_7_8_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_1.l suffix2873 = some suffix2876 := by decide +kernel

private theorem ok_root_7_8_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.l T4_8.l T5_1.r suffix2876 = some suffix2876 := by decide +kernel

private theorem ok_root_7_8_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_1.l suffix2876 = some suffix2877 := by decide +kernel

private theorem ok_root_7_8_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.l T4_8.r T5_1.r suffix2877 = some suffix2877 := by decide +kernel

private theorem ok_root_7_8_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_1.l suffix2877 = some suffix2890 := by decide +kernel

private theorem ok_root_7_8_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.r T4_8.l T5_1.r suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_7_8_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.l suffix2891 = some suffix2896 := by decide +kernel

private theorem ok_root_7_8_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.l T2_10.r T3_7.r T4_8.r T5_1.r suffix2896 = some suffix2897 := by decide +kernel

private theorem ok_root_7_8_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_7_8_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r suffix2899 = some suffix2900 := by decide +kernel

private theorem ok_root_7_8_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l suffix2900 = some suffix2901 := by decide +kernel

private theorem ok_root_7_8_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r suffix2901 = some suffix2902 := by decide +kernel

private theorem ok_root_7_8_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l suffix2902 = some suffix2935 := by decide +kernel

private theorem ok_root_7_8_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r suffix2935 = some suffix2965 := by decide +kernel

private theorem ok_root_7_8_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l suffix2965 = some suffix2998 := by decide +kernel

private theorem ok_root_7_8_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r suffix2998 = some suffix3031 := by decide +kernel

private theorem ok_root_7_8_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l suffix3031 = some suffix3032 := by decide +kernel

private theorem ok_root_7_8_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r suffix3032 = some suffix3033 := by decide +kernel

private theorem ok_root_7_8_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l suffix3033 = some suffix3034 := by decide +kernel

private theorem ok_root_7_8_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r suffix3034 = some suffix3035 := by decide +kernel

private theorem ok_root_7_8_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l suffix3035 = some suffix3067 := by decide +kernel

private theorem ok_root_7_8_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r suffix3067 = some suffix3084 := by decide +kernel

private theorem ok_root_7_8_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l suffix3084 = some suffix3117 := by decide +kernel

private theorem ok_root_7_8_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r suffix3117 = some suffix3147 := by decide +kernel

private theorem ok_root_7_8_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.l suffix3147 = some suffix3148 := by decide +kernel

private theorem ok_root_7_8_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.l T5_1.l.r suffix3148 = some suffix3149 := by decide +kernel

private theorem ok_root_7_8_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.l suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_7_8_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.l.r T5_1.l.r suffix3150 = some suffix3151 := by decide +kernel

private theorem ok_root_7_8_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.l suffix3151 = some suffix3184 := by decide +kernel

private theorem ok_root_7_8_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.l T5_1.l.r suffix3184 = some suffix3217 := by decide +kernel

private theorem ok_root_7_8_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.l suffix3217 = some suffix3250 := by decide +kernel

private theorem ok_root_7_8_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.l.r T5_1.l.r suffix3250 = some suffix3283 := by decide +kernel

private theorem ok_root_7_8_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.l suffix3283 = some suffix3284 := by decide +kernel

private theorem ok_root_7_8_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.l T5_1.l.r suffix3284 = some suffix3285 := by decide +kernel

private theorem ok_root_7_8_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.l suffix3285 = some suffix3286 := by decide +kernel

private theorem ok_root_7_8_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.l.r T5_1.l.r suffix3286 = some suffix3287 := by decide +kernel

private theorem ok_root_7_8_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.l suffix3287 = some suffix3320 := by decide +kernel

private theorem ok_root_7_8_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.l T5_1.l.r suffix3320 = some suffix3346 := by decide +kernel

private theorem ok_root_7_8_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.l suffix3346 = some suffix3379 := by decide +kernel

private theorem ok_root_7_8_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.l.r T5_1.l.r suffix3379 = some suffix3412 := by decide +kernel

private theorem ok_root_7_8_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.l suffix2897 = some suffix3412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.l suffix2898 = some suffix3412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_7_8_1_b16_b0
            · exact ok_root_7_8_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_7_8_1_b16_b2
            · exact ok_root_7_8_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_7_8_1_b16_b4
            · exact ok_root_7_8_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_7_8_1_b16_b6
            · exact ok_root_7_8_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_7_8_1_b16_b8
            · exact ok_root_7_8_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_7_8_1_b16_b10
            · exact ok_root_7_8_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
            · exact ok_root_7_8_1_b16_b12
            · exact ok_root_7_8_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_7_8_1_b16_b14
            · exact ok_root_7_8_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
            · exact ok_root_7_8_1_b16_b16
            · exact ok_root_7_8_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_7_8_1_b16_b18
            · exact ok_root_7_8_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_7_8_1_b16_b20
            · exact ok_root_7_8_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3250)
            · exact ok_root_7_8_1_b16_b22
            · exact ok_root_7_8_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
            · exact ok_root_7_8_1_b16_b24
            · exact ok_root_7_8_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_7_8_1_b16_b26
            · exact ok_root_7_8_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_7_8_1_b16_b28
            · exact ok_root_7_8_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_7_8_1_b16_b30
            · exact ok_root_7_8_1_b16_b31

private theorem ok_root_7_8_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.l T4_8.l T5_1.r suffix3412 = some suffix3532 := by decide +kernel

private theorem ok_root_7_8_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix3533 = some suffix3534 := by decide +kernel

private theorem ok_root_7_8_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_7_8_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_7_8_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix3536 = some suffix3536 := by decide +kernel

private theorem ok_root_7_8_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix3536 = some suffix3569 := by decide +kernel

private theorem ok_root_7_8_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix3569 = some suffix3600 := by decide +kernel

private theorem ok_root_7_8_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix3600 = some suffix3601 := by decide +kernel

private theorem ok_root_7_8_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix3601 = some suffix3602 := by decide +kernel

private theorem ok_root_7_8_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix3602 = some suffix3603 := by decide +kernel

private theorem ok_root_7_8_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_7_8_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_7_8_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix3605 = some suffix3605 := by decide +kernel

private theorem ok_root_7_8_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix3605 = some suffix3638 := by decide +kernel

private theorem ok_root_7_8_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix3638 = some suffix3666 := by decide +kernel

private theorem ok_root_7_8_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix3666 = some suffix3667 := by decide +kernel

private theorem ok_root_7_8_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix3667 = some suffix3668 := by decide +kernel

private theorem ok_root_7_8_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix3668 = some suffix3669 := by decide +kernel

private theorem ok_root_7_8_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix3669 = some suffix3670 := by decide +kernel

private theorem ok_root_7_8_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix3670 = some suffix3671 := by decide +kernel

private theorem ok_root_7_8_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix3671 = some suffix3672 := by decide +kernel

private theorem ok_root_7_8_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix3672 = some suffix3705 := by decide +kernel

private theorem ok_root_7_8_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix3705 = some suffix3738 := by decide +kernel

private theorem ok_root_7_8_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix3738 = some suffix3769 := by decide +kernel

private theorem ok_root_7_8_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix3769 = some suffix3799 := by decide +kernel

private theorem ok_root_7_8_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix3799 = some suffix3800 := by decide +kernel

private theorem ok_root_7_8_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix3800 = some suffix3801 := by decide +kernel

private theorem ok_root_7_8_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix3801 = some suffix3802 := by decide +kernel

private theorem ok_root_7_8_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix3802 = some suffix3803 := by decide +kernel

private theorem ok_root_7_8_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix3803 = some suffix3836 := by decide +kernel

private theorem ok_root_7_8_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix3836 = some suffix3869 := by decide +kernel

private theorem ok_root_7_8_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix3869 = some suffix3902 := by decide +kernel

private theorem ok_root_7_8_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix3902 = some suffix3933 := by decide +kernel

private theorem ok_root_7_8_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.l T4_8.r T5_1.l suffix3532 = some suffix3933 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.l T4_8.r T5_1.l suffix3533 = some suffix3933
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_7_8_1_b18_b0
            · exact ok_root_7_8_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_7_8_1_b18_b2
            · exact ok_root_7_8_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
            · exact ok_root_7_8_1_b18_b4
            · exact ok_root_7_8_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_7_8_1_b18_b6
            · exact ok_root_7_8_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
            · exact ok_root_7_8_1_b18_b8
            · exact ok_root_7_8_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
            · exact ok_root_7_8_1_b18_b10
            · exact ok_root_7_8_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
            · exact ok_root_7_8_1_b18_b12
            · exact ok_root_7_8_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_7_8_1_b18_b14
            · exact ok_root_7_8_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_7_8_1_b18_b16
            · exact ok_root_7_8_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_7_8_1_b18_b18
            · exact ok_root_7_8_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3705)
            · exact ok_root_7_8_1_b18_b20
            · exact ok_root_7_8_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
            · exact ok_root_7_8_1_b18_b22
            · exact ok_root_7_8_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
            · exact ok_root_7_8_1_b18_b24
            · exact ok_root_7_8_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
            · exact ok_root_7_8_1_b18_b26
            · exact ok_root_7_8_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_7_8_1_b18_b28
            · exact ok_root_7_8_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
            · exact ok_root_7_8_1_b18_b30
            · exact ok_root_7_8_1_b18_b31

private theorem ok_root_7_8_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.l T4_8.r T5_1.r suffix3933 = some suffix4047 := by decide +kernel

private theorem ok_root_7_8_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.l suffix4048 = some suffix4081 := by decide +kernel

private theorem ok_root_7_8_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.r suffix4081 = some suffix4114 := by decide +kernel

private theorem ok_root_7_8_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.l suffix4114 = some suffix4147 := by decide +kernel

private theorem ok_root_7_8_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.r suffix4147 = some suffix4180 := by decide +kernel

private theorem ok_root_7_8_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.l suffix4180 = some suffix4208 := by decide +kernel

private theorem ok_root_7_8_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.r suffix4208 = some suffix4235 := by decide +kernel

private theorem ok_root_7_8_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.l suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_7_8_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.r suffix4268 = some suffix4301 := by decide +kernel

private theorem ok_root_7_8_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.l suffix4301 = some suffix4334 := by decide +kernel

private theorem ok_root_7_8_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.r suffix4334 = some suffix4360 := by decide +kernel

private theorem ok_root_7_8_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.l suffix4360 = some suffix4393 := by decide +kernel

private theorem ok_root_7_8_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.r suffix4393 = some suffix4426 := by decide +kernel

private theorem ok_root_7_8_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.l suffix4426 = some suffix4445 := by decide +kernel

private theorem ok_root_7_8_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.r suffix4445 = some suffix4453 := by decide +kernel

private theorem ok_root_7_8_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l suffix4453 = some suffix4486 := by decide +kernel

private theorem ok_root_7_8_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r suffix4486 = some suffix4516 := by decide +kernel

private theorem ok_root_7_8_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.l suffix4516 = some suffix4549 := by decide +kernel

private theorem ok_root_7_8_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.l.r suffix4549 = some suffix4582 := by decide +kernel

private theorem ok_root_7_8_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.l suffix4582 = some suffix4615 := by decide +kernel

private theorem ok_root_7_8_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.l.r suffix4615 = some suffix4648 := by decide +kernel

private theorem ok_root_7_8_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.l suffix4648 = some suffix4649 := by decide +kernel

private theorem ok_root_7_8_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.l.r suffix4649 = some suffix4675 := by decide +kernel

private theorem ok_root_7_8_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.l suffix4675 = some suffix4708 := by decide +kernel

private theorem ok_root_7_8_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.l.r suffix4708 = some suffix4741 := by decide +kernel

private theorem ok_root_7_8_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.l suffix4741 = some suffix4774 := by decide +kernel

private theorem ok_root_7_8_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.l.r suffix4774 = some suffix4803 := by decide +kernel

private theorem ok_root_7_8_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.l suffix4803 = some suffix4836 := by decide +kernel

private theorem ok_root_7_8_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.l.r suffix4836 = some suffix4869 := by decide +kernel

private theorem ok_root_7_8_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.l suffix4869 = some suffix4870 := by decide +kernel

private theorem ok_root_7_8_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.l.r suffix4870 = some suffix4887 := by decide +kernel

private theorem ok_root_7_8_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l suffix4887 = some suffix4920 := by decide +kernel

private theorem ok_root_7_8_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r suffix4920 = some suffix4953 := by decide +kernel

private theorem ok_root_7_8_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.r T4_8.l T5_1.l suffix4047 = some suffix4953 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.r T4_8.l T5_1.l suffix4048 = some suffix4953
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4516)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4081)
            · exact ok_root_7_8_1_b20_b0
            · exact ok_root_7_8_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4147)
            · exact ok_root_7_8_1_b20_b2
            · exact ok_root_7_8_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4208)
            · exact ok_root_7_8_1_b20_b4
            · exact ok_root_7_8_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_7_8_1_b20_b6
            · exact ok_root_7_8_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_7_8_1_b20_b8
            · exact ok_root_7_8_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4393)
            · exact ok_root_7_8_1_b20_b10
            · exact ok_root_7_8_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4445)
            · exact ok_root_7_8_1_b20_b12
            · exact ok_root_7_8_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_7_8_1_b20_b14
            · exact ok_root_7_8_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4741)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4549)
            · exact ok_root_7_8_1_b20_b16
            · exact ok_root_7_8_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4615)
            · exact ok_root_7_8_1_b20_b18
            · exact ok_root_7_8_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4649)
            · exact ok_root_7_8_1_b20_b20
            · exact ok_root_7_8_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
            · exact ok_root_7_8_1_b20_b22
            · exact ok_root_7_8_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4774)
            · exact ok_root_7_8_1_b20_b24
            · exact ok_root_7_8_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4836)
            · exact ok_root_7_8_1_b20_b26
            · exact ok_root_7_8_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4870)
            · exact ok_root_7_8_1_b20_b28
            · exact ok_root_7_8_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4920)
            · exact ok_root_7_8_1_b20_b30
            · exact ok_root_7_8_1_b20_b31

private theorem ok_root_7_8_1_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.r.l suffix4954 = some suffix4973 := by decide +kernel

private theorem ok_root_7_8_1_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.l T5_1.r.r suffix4973 = some suffix4974 := by decide +kernel

private theorem ok_root_7_8_1_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.r.l suffix4974 = some suffix4999 := by decide +kernel

private theorem ok_root_7_8_1_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.l.r T5_1.r.r suffix4999 = some suffix5000 := by decide +kernel

private theorem ok_root_7_8_1_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.r.l suffix5000 = some suffix5001 := by decide +kernel

private theorem ok_root_7_8_1_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.l T5_1.r.r suffix5001 = some suffix5001 := by decide +kernel

private theorem ok_root_7_8_1_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.r.l suffix5001 = some suffix5022 := by decide +kernel

private theorem ok_root_7_8_1_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.l.r T5_1.r.r suffix5022 = some suffix5023 := by decide +kernel

private theorem ok_root_7_8_1_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.r.l suffix5023 = some suffix5024 := by decide +kernel

private theorem ok_root_7_8_1_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.l T5_1.r.r suffix5024 = some suffix5024 := by decide +kernel

private theorem ok_root_7_8_1_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.r.l suffix5024 = some suffix5045 := by decide +kernel

private theorem ok_root_7_8_1_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.l.r T5_1.r.r suffix5045 = some suffix5046 := by decide +kernel

private theorem ok_root_7_8_1_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.r.l suffix5046 = some suffix5047 := by decide +kernel

private theorem ok_root_7_8_1_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.l T5_1.r.r suffix5047 = some suffix5047 := by decide +kernel

private theorem ok_root_7_8_1_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.r.l suffix5047 = some suffix5062 := by decide +kernel

private theorem ok_root_7_8_1_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.l.r T5_1.r.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_7_8_1_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.r.l suffix5063 = some suffix5088 := by decide +kernel

private theorem ok_root_7_8_1_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.l T5_1.r.r suffix5088 = some suffix5089 := by decide +kernel

private theorem ok_root_7_8_1_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.r.l suffix5089 = some suffix5122 := by decide +kernel

private theorem ok_root_7_8_1_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.l.r T5_1.r.r suffix5122 = some suffix5123 := by decide +kernel

private theorem ok_root_7_8_1_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.r.l suffix5123 = some suffix5124 := by decide +kernel

private theorem ok_root_7_8_1_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.l T5_1.r.r suffix5124 = some suffix5125 := by decide +kernel

private theorem ok_root_7_8_1_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.r.l suffix5125 = some suffix5158 := by decide +kernel

private theorem ok_root_7_8_1_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.l.r T5_1.r.r suffix5158 = some suffix5159 := by decide +kernel

private theorem ok_root_7_8_1_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.r.l suffix5159 = some suffix5160 := by decide +kernel

private theorem ok_root_7_8_1_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.l T5_1.r.r suffix5160 = some suffix5160 := by decide +kernel

private theorem ok_root_7_8_1_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.r.l suffix5160 = some suffix5193 := by decide +kernel

private theorem ok_root_7_8_1_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.l.r T5_1.r.r suffix5193 = some suffix5194 := by decide +kernel

private theorem ok_root_7_8_1_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.r.l suffix5194 = some suffix5195 := by decide +kernel

private theorem ok_root_7_8_1_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.l T5_1.r.r suffix5195 = some suffix5195 := by decide +kernel

private theorem ok_root_7_8_1_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.r.l suffix5195 = some suffix5227 := by decide +kernel

private theorem ok_root_7_8_1_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.r.r suffix5227 = some suffix5228 := by decide +kernel

private theorem ok_root_7_8_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.r T4_8.l T5_1.r suffix4953 = some suffix5228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.r T4_8.l T5_1.r suffix4954 = some suffix5228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
            · exact ok_root_7_8_1_b21_b0
            · exact ok_root_7_8_1_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
            · exact ok_root_7_8_1_b21_b2
            · exact ok_root_7_8_1_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5001)
            · exact ok_root_7_8_1_b21_b4
            · exact ok_root_7_8_1_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
            · exact ok_root_7_8_1_b21_b6
            · exact ok_root_7_8_1_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
            · exact ok_root_7_8_1_b21_b8
            · exact ok_root_7_8_1_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
            · exact ok_root_7_8_1_b21_b10
            · exact ok_root_7_8_1_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_8_1_b21_b12
            · exact ok_root_7_8_1_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_7_8_1_b21_b14
            · exact ok_root_7_8_1_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
            · exact ok_root_7_8_1_b21_b16
            · exact ok_root_7_8_1_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_7_8_1_b21_b18
            · exact ok_root_7_8_1_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
            · exact ok_root_7_8_1_b21_b20
            · exact ok_root_7_8_1_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
            · exact ok_root_7_8_1_b21_b22
            · exact ok_root_7_8_1_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5160)
            · exact ok_root_7_8_1_b21_b24
            · exact ok_root_7_8_1_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
            · exact ok_root_7_8_1_b21_b26
            · exact ok_root_7_8_1_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5195)
            · exact ok_root_7_8_1_b21_b28
            · exact ok_root_7_8_1_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
            · exact ok_root_7_8_1_b21_b30
            · exact ok_root_7_8_1_b21_b31

private theorem ok_root_7_8_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix5229 = some suffix5262 := by decide +kernel

private theorem ok_root_7_8_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix5262 = some suffix5295 := by decide +kernel

private theorem ok_root_7_8_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix5295 = some suffix5296 := by decide +kernel

private theorem ok_root_7_8_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix5296 = some suffix5297 := by decide +kernel

private theorem ok_root_7_8_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix5297 = some suffix5298 := by decide +kernel

private theorem ok_root_7_8_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix5298 = some suffix5326 := by decide +kernel

private theorem ok_root_7_8_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix5326 = some suffix5327 := by decide +kernel

private theorem ok_root_7_8_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix5327 = some suffix5328 := by decide +kernel

private theorem ok_root_7_8_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix5328 = some suffix5361 := by decide +kernel

private theorem ok_root_7_8_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix5361 = some suffix5394 := by decide +kernel

private theorem ok_root_7_8_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix5394 = some suffix5395 := by decide +kernel

private theorem ok_root_7_8_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix5395 = some suffix5396 := by decide +kernel

private theorem ok_root_7_8_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix5396 = some suffix5397 := by decide +kernel

private theorem ok_root_7_8_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix5397 = some suffix5427 := by decide +kernel

private theorem ok_root_7_8_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix5427 = some suffix5428 := by decide +kernel

private theorem ok_root_7_8_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix5428 = some suffix5429 := by decide +kernel

private theorem ok_root_7_8_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix5429 = some suffix5462 := by decide +kernel

private theorem ok_root_7_8_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix5462 = some suffix5495 := by decide +kernel

private theorem ok_root_7_8_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix5495 = some suffix5527 := by decide +kernel

private theorem ok_root_7_8_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix5527 = some suffix5560 := by decide +kernel

private theorem ok_root_7_8_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix5560 = some suffix5593 := by decide +kernel

private theorem ok_root_7_8_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix5593 = some suffix5626 := by decide +kernel

private theorem ok_root_7_8_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix5626 = some suffix5627 := by decide +kernel

private theorem ok_root_7_8_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix5627 = some suffix5628 := by decide +kernel

private theorem ok_root_7_8_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix5628 = some suffix5661 := by decide +kernel

private theorem ok_root_7_8_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix5661 = some suffix5694 := by decide +kernel

private theorem ok_root_7_8_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix5694 = some suffix5727 := by decide +kernel

private theorem ok_root_7_8_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix5727 = some suffix5760 := by decide +kernel

private theorem ok_root_7_8_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix5760 = some suffix5793 := by decide +kernel

private theorem ok_root_7_8_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix5793 = some suffix5826 := by decide +kernel

private theorem ok_root_7_8_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix5826 = some suffix5827 := by decide +kernel

private theorem ok_root_7_8_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix5827 = some suffix5828 := by decide +kernel

private theorem ok_root_7_8_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.l T3_7.r T4_8.r T5_1.l suffix5228 = some suffix5828 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.r T4_8.r T5_1.l suffix5229 = some suffix5828
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
            · exact ok_root_7_8_1_b22_b0
            · exact ok_root_7_8_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
            · exact ok_root_7_8_1_b22_b2
            · exact ok_root_7_8_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
            · exact ok_root_7_8_1_b22_b4
            · exact ok_root_7_8_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
            · exact ok_root_7_8_1_b22_b6
            · exact ok_root_7_8_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_7_8_1_b22_b8
            · exact ok_root_7_8_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5395)
            · exact ok_root_7_8_1_b22_b10
            · exact ok_root_7_8_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
            · exact ok_root_7_8_1_b22_b12
            · exact ok_root_7_8_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
            · exact ok_root_7_8_1_b22_b14
            · exact ok_root_7_8_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
            · exact ok_root_7_8_1_b22_b16
            · exact ok_root_7_8_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
            · exact ok_root_7_8_1_b22_b18
            · exact ok_root_7_8_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_7_8_1_b22_b20
            · exact ok_root_7_8_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_7_8_1_b22_b22
            · exact ok_root_7_8_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5661)
            · exact ok_root_7_8_1_b22_b24
            · exact ok_root_7_8_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_7_8_1_b22_b26
            · exact ok_root_7_8_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5793)
            · exact ok_root_7_8_1_b22_b28
            · exact ok_root_7_8_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5827)
            · exact ok_root_7_8_1_b22_b30
            · exact ok_root_7_8_1_b22_b31

private theorem ok_root_7_8_1_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix5829 = some suffix5849 := by decide +kernel

private theorem ok_root_7_8_1_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix5849 = some suffix5850 := by decide +kernel

private theorem ok_root_7_8_1_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix5850 = some suffix5851 := by decide +kernel

private theorem ok_root_7_8_1_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix5851 = some suffix5851 := by decide +kernel

private theorem ok_root_7_8_1_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix5851 = some suffix5852 := by decide +kernel

private theorem ok_root_7_8_1_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix5852 = some suffix5853 := by decide +kernel

private theorem ok_root_7_8_1_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l suffix5853 = some suffix5854 := by decide +kernel

private theorem ok_root_7_8_1_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r suffix5854 = some suffix5854 := by decide +kernel

private theorem ok_root_7_8_1_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l suffix5854 = some suffix5873 := by decide +kernel

private theorem ok_root_7_8_1_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r suffix5873 = some suffix5874 := by decide +kernel

private theorem ok_root_7_8_1_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l suffix5874 = some suffix5875 := by decide +kernel

private theorem ok_root_7_8_1_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r suffix5875 = some suffix5875 := by decide +kernel

private theorem ok_root_7_8_1_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l suffix5875 = some suffix5876 := by decide +kernel

private theorem ok_root_7_8_1_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r suffix5876 = some suffix5877 := by decide +kernel

private theorem ok_root_7_8_1_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l suffix5877 = some suffix5878 := by decide +kernel

private theorem ok_root_7_8_1_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r suffix5878 = some suffix5878 := by decide +kernel

private theorem ok_root_7_8_1_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix5878 = some suffix5911 := by decide +kernel

private theorem ok_root_7_8_1_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix5911 = some suffix5932 := by decide +kernel

private theorem ok_root_7_8_1_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix5932 = some suffix5959 := by decide +kernel

private theorem ok_root_7_8_1_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix5959 = some suffix5960 := by decide +kernel

private theorem ok_root_7_8_1_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix5960 = some suffix5992 := by decide +kernel

private theorem ok_root_7_8_1_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix5992 = some suffix5993 := by decide +kernel

private theorem ok_root_7_8_1_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l suffix5993 = some suffix5994 := by decide +kernel

private theorem ok_root_7_8_1_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r suffix5994 = some suffix5995 := by decide +kernel

private theorem ok_root_7_8_1_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l suffix5995 = some suffix6028 := by decide +kernel

private theorem ok_root_7_8_1_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r suffix6028 = some suffix6045 := by decide +kernel

private theorem ok_root_7_8_1_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l suffix6045 = some suffix6076 := by decide +kernel

private theorem ok_root_7_8_1_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r suffix6076 = some suffix6077 := by decide +kernel

private theorem ok_root_7_8_1_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l suffix6077 = some suffix6110 := by decide +kernel

private theorem ok_root_7_8_1_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r suffix6110 = some suffix6111 := by decide +kernel

private theorem ok_root_7_8_1_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l suffix6111 = some suffix6112 := by decide +kernel

private theorem ok_root_7_8_1_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_6.r.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r suffix6112 = some suffix6113 := by decide +kernel

private theorem ok_root_7_8_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.l T3_7.r T4_8.r T5_1.r suffix5828 = some suffix6113 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_7.r T4_8.r T5_1.r suffix5829 = some suffix6113
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5849)
            · exact ok_root_7_8_1_b23_b0
            · exact ok_root_7_8_1_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_7_8_1_b23_b2
            · exact ok_root_7_8_1_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
            · exact ok_root_7_8_1_b23_b4
            · exact ok_root_7_8_1_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5854)
            · exact ok_root_7_8_1_b23_b6
            · exact ok_root_7_8_1_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
            · exact ok_root_7_8_1_b23_b8
            · exact ok_root_7_8_1_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_7_8_1_b23_b10
            · exact ok_root_7_8_1_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
            · exact ok_root_7_8_1_b23_b12
            · exact ok_root_7_8_1_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
            · exact ok_root_7_8_1_b23_b14
            · exact ok_root_7_8_1_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
            · exact ok_root_7_8_1_b23_b16
            · exact ok_root_7_8_1_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_7_8_1_b23_b18
            · exact ok_root_7_8_1_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
            · exact ok_root_7_8_1_b23_b20
            · exact ok_root_7_8_1_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
            · exact ok_root_7_8_1_b23_b22
            · exact ok_root_7_8_1_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6028)
            · exact ok_root_7_8_1_b23_b24
            · exact ok_root_7_8_1_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_7_8_1_b23_b26
            · exact ok_root_7_8_1_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
            · exact ok_root_7_8_1_b23_b28
            · exact ok_root_7_8_1_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6112)
            · exact ok_root_7_8_1_b23_b30
            · exact ok_root_7_8_1_b23_b31

private theorem ok_root_7_8_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_1.l suffix6113 = some suffix6252 := by decide +kernel

private theorem ok_root_7_8_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.l T5_1.r suffix6252 = some suffix6261 := by decide +kernel

private theorem ok_root_7_8_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.l suffix6261 = some suffix6410 := by decide +kernel

private theorem ok_root_7_8_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.l T4_8.r T5_1.r suffix6410 = some suffix6425 := by decide +kernel

private theorem ok_root_7_8_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix6426 = some suffix6437 := by decide +kernel

private theorem ok_root_7_8_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix6437 = some suffix6440 := by decide +kernel

private theorem ok_root_7_8_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix6440 = some suffix6470 := by decide +kernel

private theorem ok_root_7_8_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix6470 = some suffix6491 := by decide +kernel

private theorem ok_root_7_8_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix6491 = some suffix6492 := by decide +kernel

private theorem ok_root_7_8_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix6492 = some suffix6493 := by decide +kernel

private theorem ok_root_7_8_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix6493 = some suffix6507 := by decide +kernel

private theorem ok_root_7_8_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix6507 = some suffix6515 := by decide +kernel

private theorem ok_root_7_8_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix6515 = some suffix6515 := by decide +kernel

private theorem ok_root_7_8_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix6515 = some suffix6515 := by decide +kernel

private theorem ok_root_7_8_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix6515 = some suffix6516 := by decide +kernel

private theorem ok_root_7_8_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix6516 = some suffix6517 := by decide +kernel

private theorem ok_root_7_8_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix6517 = some suffix6517 := by decide +kernel

private theorem ok_root_7_8_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix6517 = some suffix6517 := by decide +kernel

private theorem ok_root_7_8_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix6517 = some suffix6518 := by decide +kernel

private theorem ok_root_7_8_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix6518 = some suffix6518 := by decide +kernel

private theorem ok_root_7_8_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.l suffix6518 = some suffix6534 := by decide +kernel

private theorem ok_root_7_8_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.l T5_1.l.r suffix6534 = some suffix6543 := by decide +kernel

private theorem ok_root_7_8_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.l suffix6543 = some suffix6576 := by decide +kernel

private theorem ok_root_7_8_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.l.r T5_1.l.r suffix6576 = some suffix6609 := by decide +kernel

private theorem ok_root_7_8_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.l suffix6609 = some suffix6610 := by decide +kernel

private theorem ok_root_7_8_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.l T5_1.l.r suffix6610 = some suffix6612 := by decide +kernel

private theorem ok_root_7_8_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.l suffix6612 = some suffix6640 := by decide +kernel

private theorem ok_root_7_8_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.l.r T5_1.l.r suffix6640 = some suffix6660 := by decide +kernel

private theorem ok_root_7_8_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.l suffix6660 = some suffix6661 := by decide +kernel

private theorem ok_root_7_8_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.l T5_1.l.r suffix6661 = some suffix6661 := by decide +kernel

private theorem ok_root_7_8_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.l suffix6661 = some suffix6672 := by decide +kernel

private theorem ok_root_7_8_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.l.r T5_1.l.r suffix6672 = some suffix6679 := by decide +kernel

private theorem ok_root_7_8_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.l suffix6679 = some suffix6679 := by decide +kernel

private theorem ok_root_7_8_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.l T5_1.l.r suffix6679 = some suffix6679 := by decide +kernel

private theorem ok_root_7_8_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.l suffix6679 = some suffix6682 := by decide +kernel

private theorem ok_root_7_8_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.l.r T5_1.l.r suffix6682 = some suffix6683 := by decide +kernel

private theorem ok_root_7_8_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.l suffix6425 = some suffix6683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.l suffix6426 = some suffix6683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6437)
            · exact ok_root_7_8_1_b28_b0
            · exact ok_root_7_8_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6470)
            · exact ok_root_7_8_1_b28_b2
            · exact ok_root_7_8_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_7_8_1_b28_b4
            · exact ok_root_7_8_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6507)
            · exact ok_root_7_8_1_b28_b6
            · exact ok_root_7_8_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_7_8_1_b28_b8
            · exact ok_root_7_8_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
            · exact ok_root_7_8_1_b28_b10
            · exact ok_root_7_8_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_7_8_1_b28_b12
            · exact ok_root_7_8_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
            · exact ok_root_7_8_1_b28_b14
            · exact ok_root_7_8_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_7_8_1_b28_b16
            · exact ok_root_7_8_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6576)
            · exact ok_root_7_8_1_b28_b18
            · exact ok_root_7_8_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6610)
            · exact ok_root_7_8_1_b28_b20
            · exact ok_root_7_8_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6640)
            · exact ok_root_7_8_1_b28_b22
            · exact ok_root_7_8_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_7_8_1_b28_b24
            · exact ok_root_7_8_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_7_8_1_b28_b26
            · exact ok_root_7_8_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
            · exact ok_root_7_8_1_b28_b28
            · exact ok_root_7_8_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_7_8_1_b28_b30
            · exact ok_root_7_8_1_b28_b31

private theorem ok_root_7_8_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.l T5_1.r suffix6683 = some suffix6718 := by decide +kernel

private theorem ok_root_7_8_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix6719 = some suffix6748 := by decide +kernel

private theorem ok_root_7_8_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix6748 = some suffix6771 := by decide +kernel

private theorem ok_root_7_8_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix6771 = some suffix6772 := by decide +kernel

private theorem ok_root_7_8_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix6772 = some suffix6773 := by decide +kernel

private theorem ok_root_7_8_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix6773 = some suffix6774 := by decide +kernel

private theorem ok_root_7_8_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix6774 = some suffix6775 := by decide +kernel

private theorem ok_root_7_8_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix6775 = some suffix6776 := by decide +kernel

private theorem ok_root_7_8_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix6776 = some suffix6777 := by decide +kernel

private theorem ok_root_7_8_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix6777 = some suffix6778 := by decide +kernel

private theorem ok_root_7_8_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix6778 = some suffix6779 := by decide +kernel

private theorem ok_root_7_8_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix6779 = some suffix6780 := by decide +kernel

private theorem ok_root_7_8_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix6780 = some suffix6781 := by decide +kernel

private theorem ok_root_7_8_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix6781 = some suffix6782 := by decide +kernel

private theorem ok_root_7_8_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix6782 = some suffix6783 := by decide +kernel

private theorem ok_root_7_8_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix6783 = some suffix6783 := by decide +kernel

private theorem ok_root_7_8_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.l T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix6783 = some suffix6784 := by decide +kernel

private theorem ok_root_7_8_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.l suffix6784 = some suffix6817 := by decide +kernel

private theorem ok_root_7_8_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.l T5_1.l.r suffix6817 = some suffix6850 := by decide +kernel

private theorem ok_root_7_8_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.l suffix6850 = some suffix6877 := by decide +kernel

private theorem ok_root_7_8_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.l T4_8.r.r T5_1.l.r suffix6877 = some suffix6910 := by decide +kernel

private theorem ok_root_7_8_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.l suffix6910 = some suffix6942 := by decide +kernel

private theorem ok_root_7_8_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.l T5_1.l.r suffix6942 = some suffix6975 := by decide +kernel

private theorem ok_root_7_8_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.l suffix6975 = some suffix6976 := by decide +kernel

private theorem ok_root_7_8_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.l T3_7.r.r T4_8.r.r T5_1.l.r suffix6976 = some suffix6977 := by decide +kernel

private theorem ok_root_7_8_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.l suffix6977 = some suffix7001 := by decide +kernel

private theorem ok_root_7_8_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.l T5_1.l.r suffix7001 = some suffix7022 := by decide +kernel

private theorem ok_root_7_8_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.l suffix7022 = some suffix7029 := by decide +kernel

private theorem ok_root_7_8_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.l T4_8.r.r T5_1.l.r suffix7029 = some suffix7044 := by decide +kernel

private theorem ok_root_7_8_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.l suffix7044 = some suffix7054 := by decide +kernel

private theorem ok_root_7_8_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.l T5_1.l.r suffix7054 = some suffix7067 := by decide +kernel

private theorem ok_root_7_8_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.l suffix7067 = some suffix7068 := by decide +kernel

private theorem ok_root_7_8_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.r.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_6.r.r T2_10.r.r T3_7.r.r T4_8.r.r T5_1.l.r suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_7_8_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6718 = some suffix7069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.l suffix6719 = some suffix7069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6748)
            · exact ok_root_7_8_1_b30_b0
            · exact ok_root_7_8_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
            · exact ok_root_7_8_1_b30_b2
            · exact ok_root_7_8_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6774)
            · exact ok_root_7_8_1_b30_b4
            · exact ok_root_7_8_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
            · exact ok_root_7_8_1_b30_b6
            · exact ok_root_7_8_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_7_8_1_b30_b8
            · exact ok_root_7_8_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
            · exact ok_root_7_8_1_b30_b10
            · exact ok_root_7_8_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6782)
            · exact ok_root_7_8_1_b30_b12
            · exact ok_root_7_8_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6783)
            · exact ok_root_7_8_1_b30_b14
            · exact ok_root_7_8_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
            · exact ok_root_7_8_1_b30_b16
            · exact ok_root_7_8_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6877)
            · exact ok_root_7_8_1_b30_b18
            · exact ok_root_7_8_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
            · exact ok_root_7_8_1_b30_b20
            · exact ok_root_7_8_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
            · exact ok_root_7_8_1_b30_b22
            · exact ok_root_7_8_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7001)
            · exact ok_root_7_8_1_b30_b24
            · exact ok_root_7_8_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
            · exact ok_root_7_8_1_b30_b26
            · exact ok_root_7_8_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7054)
            · exact ok_root_7_8_1_b30_b28
            · exact ok_root_7_8_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_7_8_1_b30_b30
            · exact ok_root_7_8_1_b30_b31

private theorem ok_root_7_8_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_1.r.v) T1_6.r T2_10.r T3_7.r T4_8.r T5_1.r suffix7069 = some suffix7172 := by decide +kernel

private theorem ok_root_7_8_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_1.v) T1_6 T2_10 T3_7 T4_8 T5_1 suffix2479 = some suffix7172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_7 T4_8 T5_1 suffix2480 = some suffix7172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_7_8_1_b0
            · exact ok_root_7_8_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
            · exact ok_root_7_8_1_b2
            · exact ok_root_7_8_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_7_8_1_b4
            · exact ok_root_7_8_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_7_8_1_b6
            · exact ok_root_7_8_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_7_8_1_b8
            · exact ok_root_7_8_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_7_8_1_b10
            · exact ok_root_7_8_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_7_8_1_b12
            · exact ok_root_7_8_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2896)
            · exact ok_root_7_8_1_b14
            · exact ok_root_7_8_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3412)
            · exact ok_root_7_8_1_b16
            · exact ok_root_7_8_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3933)
            · exact ok_root_7_8_1_b18
            · exact ok_root_7_8_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_7_8_1_b20
            · exact ok_root_7_8_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5828)
            · exact ok_root_7_8_1_b22
            · exact ok_root_7_8_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_7_8_1_b24
            · exact ok_root_7_8_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
            · exact ok_root_7_8_1_b26
            · exact ok_root_7_8_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6683)
            · exact ok_root_7_8_1_b28
            · exact ok_root_7_8_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_7_8_1_b30
            · exact ok_root_7_8_1_b31

private theorem ok_root_7_8_2 : run_root_7_8 T5_2 suffix7172 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix7181 = some suffix7181 := by decide +kernel

private theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix7181 = some suffix7184 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix621 = some suffix7184 := by
  have h12 : allH [] run_root_7_8 suffix7184 = some suffix7184 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

private theorem ok_root_7_9 : run_root_7 T4_9 suffix7184 = some suffix7235 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix7235 = some suffix7237 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix7237 = some suffix7238 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix314 = some suffix7238 := by
  have h12 : allH [] run_root_7 suffix7238 = some suffix7238 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add v.v) T1_6 T2_10 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix7238 = some suffix7239 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix7239 = some suffix7277 := by decide +kernel

private noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add T4_2.v).add v.v) T1_6 T2_10 T3_8 T4_2 v

private theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix7277 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_9 : run_root_8_2 T5_9 suffix7281 = some suffix7281 := by decide +kernel

private theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix7281 = some suffix7286 := by decide +kernel

private theorem ok_root_8_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.l suffix7287 = some suffix7290 := by decide +kernel

private theorem ok_root_8_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.l T5_11.r suffix7290 = some suffix7291 := by decide +kernel

private theorem ok_root_8_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.l suffix7291 = some suffix7291 := by decide +kernel

private theorem ok_root_8_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.l T4_2.r T5_11.r suffix7291 = some suffix7291 := by decide +kernel

private theorem ok_root_8_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.l suffix7291 = some suffix7306 := by decide +kernel

private theorem ok_root_8_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.l T5_11.r suffix7306 = some suffix7320 := by decide +kernel

private theorem ok_root_8_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.l suffix7320 = some suffix7322 := by decide +kernel

private theorem ok_root_8_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_8.r T4_2.r T5_11.r suffix7322 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.l suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.l T5_11.r suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.l suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.l T4_2.r T5_11.r suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.l suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.l T5_11.r suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.l suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_8.r T4_2.r T5_11.r suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_8_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.l suffix7324 = some suffix7328 := by decide +kernel

private theorem ok_root_8_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.l T5_11.r suffix7328 = some suffix7329 := by decide +kernel

private theorem ok_root_8_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.l suffix7329 = some suffix7330 := by decide +kernel

private theorem ok_root_8_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.l T4_2.r T5_11.r suffix7330 = some suffix7330 := by decide +kernel

private theorem ok_root_8_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.l suffix7330 = some suffix7496 := by decide +kernel

private theorem ok_root_8_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.l T5_11.r suffix7496 = some suffix7647 := by decide +kernel

private theorem ok_root_8_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.l suffix7647 = some suffix7697 := by decide +kernel

private theorem ok_root_8_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_8.r T4_2.r T5_11.r suffix7697 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.l suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.l T5_11.r suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.l suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.l T4_2.r T5_11.r suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.l suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_8_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.l T5_11.r suffix7749 = some suffix7750 := by decide +kernel

private theorem ok_root_8_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.l suffix7750 = some suffix7750 := by decide +kernel

private theorem ok_root_8_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_8.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_8.r T4_2.r T5_11.r suffix7750 = some suffix7750 := by decide +kernel

private theorem ok_root_8_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_8.v).add T4_2.v).add T5_11.v) T1_6 T2_10 T3_8 T4_2 T5_11 suffix7286 = some suffix7750 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_8 T4_2 T5_11 suffix7287 = some suffix7750
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7290)
            · exact ok_root_8_2_11_b0
            · exact ok_root_8_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
            · exact ok_root_8_2_11_b2
            · exact ok_root_8_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_8_2_11_b4
            · exact ok_root_8_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7322)
            · exact ok_root_8_2_11_b6
            · exact ok_root_8_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b8
            · exact ok_root_8_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b10
            · exact ok_root_8_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b12
            · exact ok_root_8_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_8_2_11_b14
            · exact ok_root_8_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7328)
            · exact ok_root_8_2_11_b16
            · exact ok_root_8_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
            · exact ok_root_8_2_11_b18
            · exact ok_root_8_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7496)
            · exact ok_root_8_2_11_b20
            · exact ok_root_8_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7697)
            · exact ok_root_8_2_11_b22
            · exact ok_root_8_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b24
            · exact ok_root_8_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b26
            · exact ok_root_8_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_8_2_11_b28
            · exact ok_root_8_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
            · exact ok_root_8_2_11_b30
            · exact ok_root_8_2_11_b31

private theorem ok_root_8_2 : run_root_8 T4_2 suffix7277 = some suffix7750 := by
  have h12 : allH [] run_root_8_2 suffix7750 = some suffix7750 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

private theorem ok_root_8_3 : run_root_8 T4_3 suffix7750 = some suffix7752 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix7752 = some suffix7753 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix7753 = some suffix7754 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix7754 = some suffix7754 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix7754 = some suffix7763 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix7763 = some suffix7874 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix7874 = some suffix7881 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix7881 = some suffix7881 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix7881 = some suffix7881 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix7238 = some suffix7881 := by
  have h12 : allH [] run_root_8 suffix7881 = some suffix7881 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add v.v) T1_6 T2_10 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix7881 = some suffix7881 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix7881 = some suffix7921 := by decide +kernel

private noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add T4_2.v).add v.v) T1_6 T2_10 T3_9 T4_2 v

private theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix7921 = some suffix7986 := by decide +kernel

private theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix7986 = some suffix7987 := by decide +kernel

private theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix7987 = some suffix7988 := by decide +kernel

private theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix7988 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_9 : run_root_9_2 T5_9 suffix7989 = some suffix7989 := by decide +kernel

private theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix7989 = some suffix7994 := by decide +kernel

private theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.l T4_2.l T5_11.l suffix7995 = some suffix8007 := by decide +kernel

private theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_9.l T4_2.l T5_11.r suffix8007 = some suffix8028 := by decide +kernel

private theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.l T4_2.r T5_11.l suffix8028 = some suffix8029 := by decide +kernel

private theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_9.l T4_2.r T5_11.r suffix8029 = some suffix8034 := by decide +kernel

private theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.r T4_2.l T5_11.l suffix8034 = some suffix8035 := by decide +kernel

private theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.l T3_9.r T4_2.l T5_11.r suffix8035 = some suffix8036 := by decide +kernel

private theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.l T3_9.r T4_2.r T5_11.l suffix8036 = some suffix8036 := by decide +kernel

private theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.l T3_9.r T4_2.r T5_11.r suffix8036 = some suffix8037 := by decide +kernel

private theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_9.l T4_2.l T5_11.l suffix8037 = some suffix8037 := by decide +kernel

private theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_9.l T4_2.l T5_11.r suffix8037 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_9.l T4_2.r T5_11.l suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_9.l T4_2.r T5_11.r suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_10.r T3_9.r T4_2.l T5_11.l suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_10.r T3_9.r T4_2.l T5_11.r suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_10.r T3_9.r T4_2.r T5_11.l suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_10.r T3_9.r T4_2.r T5_11.r suffix8038 = some suffix8038 := by decide +kernel

private theorem ok_root_9_2_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_11.l.l suffix8039 = some suffix8040 := by decide +kernel

private theorem ok_root_9_2_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_11.l.r suffix8040 = some suffix8073 := by decide +kernel

private theorem ok_root_9_2_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_11.l.l suffix8073 = some suffix8074 := by decide +kernel

private theorem ok_root_9_2_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_11.l.r suffix8074 = some suffix8107 := by decide +kernel

private theorem ok_root_9_2_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_11.l.l suffix8107 = some suffix8108 := by decide +kernel

private theorem ok_root_9_2_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_11.l.r suffix8108 = some suffix8133 := by decide +kernel

private theorem ok_root_9_2_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_11.l.l suffix8133 = some suffix8134 := by decide +kernel

private theorem ok_root_9_2_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_11.l.r suffix8134 = some suffix8165 := by decide +kernel

private theorem ok_root_9_2_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_11.l.l suffix8165 = some suffix8165 := by decide +kernel

private theorem ok_root_9_2_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_11.l.r suffix8165 = some suffix8166 := by decide +kernel

private theorem ok_root_9_2_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_11.l.l suffix8166 = some suffix8166 := by decide +kernel

private theorem ok_root_9_2_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_11.l.r suffix8166 = some suffix8167 := by decide +kernel

private theorem ok_root_9_2_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_11.l.l suffix8167 = some suffix8167 := by decide +kernel

private theorem ok_root_9_2_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_11.l.r suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_9_2_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_11.l.l suffix8168 = some suffix8168 := by decide +kernel

private theorem ok_root_9_2_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_11.l.r suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_9_2_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_11.l.l suffix8169 = some suffix8170 := by decide +kernel

private theorem ok_root_9_2_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_11.l.r suffix8170 = some suffix8203 := by decide +kernel

private theorem ok_root_9_2_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_11.l.l suffix8203 = some suffix8204 := by decide +kernel

private theorem ok_root_9_2_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_11.l.r suffix8204 = some suffix8237 := by decide +kernel

private theorem ok_root_9_2_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_11.l.l suffix8237 = some suffix8238 := by decide +kernel

private theorem ok_root_9_2_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_11.l.r suffix8238 = some suffix8269 := by decide +kernel

private theorem ok_root_9_2_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_11.l.l suffix8269 = some suffix8270 := by decide +kernel

private theorem ok_root_9_2_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_11.l.r suffix8270 = some suffix8303 := by decide +kernel

private theorem ok_root_9_2_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_11.l.l suffix8303 = some suffix8303 := by decide +kernel

private theorem ok_root_9_2_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_11.l.r suffix8303 = some suffix8304 := by decide +kernel

private theorem ok_root_9_2_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_11.l.l suffix8304 = some suffix8305 := by decide +kernel

private theorem ok_root_9_2_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_11.l.r suffix8305 = some suffix8306 := by decide +kernel

private theorem ok_root_9_2_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.l.l suffix8306 = some suffix8306 := by decide +kernel

private theorem ok_root_9_2_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.l.r suffix8306 = some suffix8307 := by decide +kernel

private theorem ok_root_9_2_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.l.l suffix8307 = some suffix8308 := by decide +kernel

private theorem ok_root_9_2_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.l.r suffix8308 = some suffix8309 := by decide +kernel

private theorem ok_root_9_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.l suffix8038 = some suffix8309 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.l suffix8039 = some suffix8309
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8040)
            · exact ok_root_9_2_11_b16_b0
            · exact ok_root_9_2_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
            · exact ok_root_9_2_11_b16_b2
            · exact ok_root_9_2_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8108)
            · exact ok_root_9_2_11_b16_b4
            · exact ok_root_9_2_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_9_2_11_b16_b6
            · exact ok_root_9_2_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_9_2_11_b16_b8
            · exact ok_root_9_2_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
            · exact ok_root_9_2_11_b16_b10
            · exact ok_root_9_2_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
            · exact ok_root_9_2_11_b16_b12
            · exact ok_root_9_2_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
            · exact ok_root_9_2_11_b16_b14
            · exact ok_root_9_2_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
            · exact ok_root_9_2_11_b16_b16
            · exact ok_root_9_2_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
            · exact ok_root_9_2_11_b16_b18
            · exact ok_root_9_2_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
            · exact ok_root_9_2_11_b16_b20
            · exact ok_root_9_2_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8270)
            · exact ok_root_9_2_11_b16_b22
            · exact ok_root_9_2_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8303)
            · exact ok_root_9_2_11_b16_b24
            · exact ok_root_9_2_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8305)
            · exact ok_root_9_2_11_b16_b26
            · exact ok_root_9_2_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8306)
            · exact ok_root_9_2_11_b16_b28
            · exact ok_root_9_2_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8308)
            · exact ok_root_9_2_11_b16_b30
            · exact ok_root_9_2_11_b16_b31

private theorem ok_root_9_2_11_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_11.r.l suffix8310 = some suffix8343 := by decide +kernel

private theorem ok_root_9_2_11_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.l T5_11.r.r suffix8343 = some suffix8344 := by decide +kernel

private theorem ok_root_9_2_11_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_11.r.l suffix8344 = some suffix8377 := by decide +kernel

private theorem ok_root_9_2_11_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.l.r T5_11.r.r suffix8377 = some suffix8406 := by decide +kernel

private theorem ok_root_9_2_11_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_11.r.l suffix8406 = some suffix8439 := by decide +kernel

private theorem ok_root_9_2_11_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.l T5_11.r.r suffix8439 = some suffix8440 := by decide +kernel

private theorem ok_root_9_2_11_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_11.r.l suffix8440 = some suffix8473 := by decide +kernel

private theorem ok_root_9_2_11_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.l.r T5_11.r.r suffix8473 = some suffix8506 := by decide +kernel

private theorem ok_root_9_2_11_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_11.r.l suffix8506 = some suffix8507 := by decide +kernel

private theorem ok_root_9_2_11_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.l T5_11.r.r suffix8507 = some suffix8508 := by decide +kernel

private theorem ok_root_9_2_11_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_11.r.l suffix8508 = some suffix8509 := by decide +kernel

private theorem ok_root_9_2_11_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.l.r T5_11.r.r suffix8509 = some suffix8510 := by decide +kernel

private theorem ok_root_9_2_11_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.l suffix8510 = some suffix8511 := by decide +kernel

private theorem ok_root_9_2_11_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.r suffix8511 = some suffix8512 := by decide +kernel

private theorem ok_root_9_2_11_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.l suffix8512 = some suffix8513 := by decide +kernel

private theorem ok_root_9_2_11_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.r suffix8513 = some suffix8514 := by decide +kernel

private theorem ok_root_9_2_11_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_11.r.l suffix8514 = some suffix8545 := by decide +kernel

private theorem ok_root_9_2_11_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.l T5_11.r.r suffix8545 = some suffix8546 := by decide +kernel

private theorem ok_root_9_2_11_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_11.r.l suffix8546 = some suffix8579 := by decide +kernel

private theorem ok_root_9_2_11_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.l.r T5_11.r.r suffix8579 = some suffix8610 := by decide +kernel

private theorem ok_root_9_2_11_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_11.r.l suffix8610 = some suffix8643 := by decide +kernel

private theorem ok_root_9_2_11_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.l T5_11.r.r suffix8643 = some suffix8644 := by decide +kernel

private theorem ok_root_9_2_11_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_11.r.l suffix8644 = some suffix8677 := by decide +kernel

private theorem ok_root_9_2_11_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.l.r T5_11.r.r suffix8677 = some suffix8710 := by decide +kernel

private theorem ok_root_9_2_11_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_11.r.l suffix8710 = some suffix8711 := by decide +kernel

private theorem ok_root_9_2_11_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.l T5_11.r.r suffix8711 = some suffix8712 := by decide +kernel

private theorem ok_root_9_2_11_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_11.r.l suffix8712 = some suffix8713 := by decide +kernel

private theorem ok_root_9_2_11_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.l.r T5_11.r.r suffix8713 = some suffix8714 := by decide +kernel

private theorem ok_root_9_2_11_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.l suffix8714 = some suffix8715 := by decide +kernel

private theorem ok_root_9_2_11_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.r suffix8715 = some suffix8716 := by decide +kernel

private theorem ok_root_9_2_11_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.l suffix8716 = some suffix8717 := by decide +kernel

private theorem ok_root_9_2_11_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.r suffix8717 = some suffix8718 := by decide +kernel

private theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.r suffix8309 = some suffix8718 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.r suffix8310 = some suffix8718
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_9_2_11_b17_b0
            · exact ok_root_9_2_11_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8377)
            · exact ok_root_9_2_11_b17_b2
            · exact ok_root_9_2_11_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_9_2_11_b17_b4
            · exact ok_root_9_2_11_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_9_2_11_b17_b6
            · exact ok_root_9_2_11_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_9_2_11_b17_b8
            · exact ok_root_9_2_11_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
            · exact ok_root_9_2_11_b17_b10
            · exact ok_root_9_2_11_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
            · exact ok_root_9_2_11_b17_b12
            · exact ok_root_9_2_11_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
            · exact ok_root_9_2_11_b17_b14
            · exact ok_root_9_2_11_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
            · exact ok_root_9_2_11_b17_b16
            · exact ok_root_9_2_11_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
            · exact ok_root_9_2_11_b17_b18
            · exact ok_root_9_2_11_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
            · exact ok_root_9_2_11_b17_b20
            · exact ok_root_9_2_11_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8677)
            · exact ok_root_9_2_11_b17_b22
            · exact ok_root_9_2_11_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8711)
            · exact ok_root_9_2_11_b17_b24
            · exact ok_root_9_2_11_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8713)
            · exact ok_root_9_2_11_b17_b26
            · exact ok_root_9_2_11_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_9_2_11_b17_b28
            · exact ok_root_9_2_11_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
            · exact ok_root_9_2_11_b17_b30
            · exact ok_root_9_2_11_b17_b31

private theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.l suffix8718 = some suffix8844 := by decide +kernel

private theorem ok_root_9_2_11_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix8845 = some suffix8865 := by decide +kernel

private theorem ok_root_9_2_11_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix8865 = some suffix8866 := by decide +kernel

private theorem ok_root_9_2_11_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix8866 = some suffix8867 := by decide +kernel

private theorem ok_root_9_2_11_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix8867 = some suffix8868 := by decide +kernel

private theorem ok_root_9_2_11_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix8868 = some suffix8895 := by decide +kernel

private theorem ok_root_9_2_11_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix8895 = some suffix8896 := by decide +kernel

private theorem ok_root_9_2_11_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix8896 = some suffix8897 := by decide +kernel

private theorem ok_root_9_2_11_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix8897 = some suffix8898 := by decide +kernel

private theorem ok_root_9_2_11_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix8898 = some suffix8899 := by decide +kernel

private theorem ok_root_9_2_11_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix8899 = some suffix8900 := by decide +kernel

private theorem ok_root_9_2_11_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix8900 = some suffix8900 := by decide +kernel

private theorem ok_root_9_2_11_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix8900 = some suffix8900 := by decide +kernel

private theorem ok_root_9_2_11_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix8900 = some suffix8901 := by decide +kernel

private theorem ok_root_9_2_11_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix8901 = some suffix8902 := by decide +kernel

private theorem ok_root_9_2_11_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix8902 = some suffix8902 := by decide +kernel

private theorem ok_root_9_2_11_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix8902 = some suffix8902 := by decide +kernel

private theorem ok_root_9_2_11_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix8902 = some suffix8935 := by decide +kernel

private theorem ok_root_9_2_11_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix8935 = some suffix8962 := by decide +kernel

private theorem ok_root_9_2_11_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix8962 = some suffix8978 := by decide +kernel

private theorem ok_root_9_2_11_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix8978 = some suffix8979 := by decide +kernel

private theorem ok_root_9_2_11_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix8979 = some suffix9012 := by decide +kernel

private theorem ok_root_9_2_11_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix9012 = some suffix9045 := by decide +kernel

private theorem ok_root_9_2_11_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix9045 = some suffix9070 := by decide +kernel

private theorem ok_root_9_2_11_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix9070 = some suffix9085 := by decide +kernel

private theorem ok_root_9_2_11_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix9085 = some suffix9099 := by decide +kernel

private theorem ok_root_9_2_11_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix9099 = some suffix9105 := by decide +kernel

private theorem ok_root_9_2_11_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix9105 = some suffix9106 := by decide +kernel

private theorem ok_root_9_2_11_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix9106 = some suffix9107 := by decide +kernel

private theorem ok_root_9_2_11_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix9107 = some suffix9132 := by decide +kernel

private theorem ok_root_9_2_11_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix9132 = some suffix9149 := by decide +kernel

private theorem ok_root_9_2_11_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix9149 = some suffix9150 := by decide +kernel

private theorem ok_root_9_2_11_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix9150 = some suffix9151 := by decide +kernel

private theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.r suffix8844 = some suffix9151 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.r suffix8845 = some suffix9151
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
            · exact ok_root_9_2_11_b19_b0
            · exact ok_root_9_2_11_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8867)
            · exact ok_root_9_2_11_b19_b2
            · exact ok_root_9_2_11_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8895)
            · exact ok_root_9_2_11_b19_b4
            · exact ok_root_9_2_11_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
            · exact ok_root_9_2_11_b19_b6
            · exact ok_root_9_2_11_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8899)
            · exact ok_root_9_2_11_b19_b8
            · exact ok_root_9_2_11_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
            · exact ok_root_9_2_11_b19_b10
            · exact ok_root_9_2_11_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8901)
            · exact ok_root_9_2_11_b19_b12
            · exact ok_root_9_2_11_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
            · exact ok_root_9_2_11_b19_b14
            · exact ok_root_9_2_11_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8935)
            · exact ok_root_9_2_11_b19_b16
            · exact ok_root_9_2_11_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_9_2_11_b19_b18
            · exact ok_root_9_2_11_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_9_2_11_b19_b20
            · exact ok_root_9_2_11_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
            · exact ok_root_9_2_11_b19_b22
            · exact ok_root_9_2_11_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9099)
            · exact ok_root_9_2_11_b19_b24
            · exact ok_root_9_2_11_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
            · exact ok_root_9_2_11_b19_b26
            · exact ok_root_9_2_11_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
            · exact ok_root_9_2_11_b19_b28
            · exact ok_root_9_2_11_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
            · exact ok_root_9_2_11_b19_b30
            · exact ok_root_9_2_11_b19_b31

private theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.l suffix9151 = some suffix9222 := by decide +kernel

private theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.r suffix9222 = some suffix9317 := by decide +kernel

private theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.l suffix9317 = some suffix9351 := by decide +kernel

private theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.r suffix9351 = some suffix9438 := by decide +kernel

private theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.l suffix9438 = some suffix9439 := by decide +kernel

private theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.r suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.l suffix9440 = some suffix9440 := by decide +kernel

private theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.r suffix9440 = some suffix9443 := by decide +kernel

private theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.l suffix9443 = some suffix9444 := by decide +kernel

private theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.r suffix9444 = some suffix9445 := by decide +kernel

private theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.l suffix9445 = some suffix9445 := by decide +kernel

private theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.r suffix9445 = some suffix9446 := by decide +kernel

private theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_6 T2_10 T3_9 T4_2 T5_11 suffix7994 = some suffix9446 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_9 T4_2 T5_11 suffix7995 = some suffix9446
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8037)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8844)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9444)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

private theorem ok_root_9_2 : run_root_9 T4_2 suffix7921 = some suffix9446 := by
  have h12 : allH [] run_root_9_2 suffix9446 = some suffix9446 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

private theorem ok_root_9_3 : run_root_9 T4_3 suffix9446 = some suffix9454 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix9454 = some suffix9456 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix9456 = some suffix9458 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix9458 = some suffix9459 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix9459 = some suffix9459 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix9459 = some suffix9462 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix9462 = some suffix9463 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix9463 = some suffix9463 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix9463 = some suffix9463 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix7881 = some suffix9463 := by
  have h12 : allH [] run_root_9 suffix9463 = some suffix9463 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix9463 = some suffix9502 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9502 = some suffix9525 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_10.v) T1_6 T2_10 L3 L4 L5 suffix0 = some suffix9525 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_10 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_10 L3 L4 L5 hs_6_10 = true := by
  rw [Replay06_10.original]
  exact Replay06_10.checked
#print axioms sub2_6_10
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_10 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
