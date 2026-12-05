import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_3.v).add v.v) T1_4 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_7.v).add v.v) T1_4 T2_3 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix134 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix134 = some suffix264 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix264 = some suffix440 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix440 = some suffix443 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix443 = some suffix446 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix446 = some suffix454 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix454 = some suffix458 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix458 = some suffix460 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix460 = some suffix461 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix461 = some suffix461 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix461 = some suffix461 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix461 = some suffix461 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix132 = some suffix461 := by
  have h12 : allH [] run_root_7 suffix461 = some suffix461 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix461 = some suffix507 := by decide +kernel

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_9.v).add v.v) T1_4 T2_3 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix507 = some suffix517 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix517 = some suffix750 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix750 = some suffix787 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix787 = some suffix788 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix788 = some suffix788 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix788 = some suffix790 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix790 = some suffix792 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix792 = some suffix794 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix794 = some suffix796 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix796 = some suffix797 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix797 = some suffix797 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix797 = some suffix798 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix507 = some suffix798 := by
  have h12 : allH [] run_root_9 suffix798 = some suffix798 := rfl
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

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add v.v) T1_4 T2_3 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix798 = some suffix861 := by decide +kernel

private noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add v.v) T1_4 T2_3 T3_10 T4_1 v

private theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix861 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix864 = some suffix864 := by decide +kernel

private theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix864 = some suffix866 := by decide +kernel

private theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.l suffix867 = some suffix968 := by decide +kernel

private theorem ok_root_10_1_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix969 = some suffix970 := by decide +kernel

private theorem ok_root_10_1_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix970 = some suffix971 := by decide +kernel

private theorem ok_root_10_1_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix971 = some suffix1004 := by decide +kernel

private theorem ok_root_10_1_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix1004 = some suffix1033 := by decide +kernel

private theorem ok_root_10_1_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_10_1_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix1034 = some suffix1035 := by decide +kernel

private theorem ok_root_10_1_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix1035 = some suffix1066 := by decide +kernel

private theorem ok_root_10_1_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix1066 = some suffix1087 := by decide +kernel

private theorem ok_root_10_1_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix1087 = some suffix1088 := by decide +kernel

private theorem ok_root_10_1_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix1088 = some suffix1089 := by decide +kernel

private theorem ok_root_10_1_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix1089 = some suffix1090 := by decide +kernel

private theorem ok_root_10_1_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_10_1_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_10_1_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix1092 = some suffix1093 := by decide +kernel

private theorem ok_root_10_1_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix1093 = some suffix1109 := by decide +kernel

private theorem ok_root_10_1_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix1109 = some suffix1128 := by decide +kernel

private theorem ok_root_10_1_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix1128 = some suffix1161 := by decide +kernel

private theorem ok_root_10_1_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix1161 = some suffix1190 := by decide +kernel

private theorem ok_root_10_1_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix1190 = some suffix1223 := by decide +kernel

private theorem ok_root_10_1_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix1223 = some suffix1256 := by decide +kernel

private theorem ok_root_10_1_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix1256 = some suffix1286 := by decide +kernel

private theorem ok_root_10_1_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix1286 = some suffix1312 := by decide +kernel

private theorem ok_root_10_1_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix1312 = some suffix1345 := by decide +kernel

private theorem ok_root_10_1_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix1345 = some suffix1378 := by decide +kernel

private theorem ok_root_10_1_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix1378 = some suffix1379 := by decide +kernel

private theorem ok_root_10_1_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix1379 = some suffix1396 := by decide +kernel

private theorem ok_root_10_1_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix1396 = some suffix1429 := by decide +kernel

private theorem ok_root_10_1_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix1429 = some suffix1462 := by decide +kernel

private theorem ok_root_10_1_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix1462 = some suffix1473 := by decide +kernel

private theorem ok_root_10_1_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix1473 = some suffix1491 := by decide +kernel

private theorem ok_root_10_1_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix1491 = some suffix1521 := by decide +kernel

private theorem ok_root_10_1_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix1521 = some suffix1554 := by decide +kernel

private theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.r suffix968 = some suffix1554 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.r suffix969 = some suffix1554
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_10_1_10_b1_b0
            · exact ok_root_10_1_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
            · exact ok_root_10_1_10_b1_b2
            · exact ok_root_10_1_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
            · exact ok_root_10_1_10_b1_b4
            · exact ok_root_10_1_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_10_1_10_b1_b6
            · exact ok_root_10_1_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
            · exact ok_root_10_1_10_b1_b8
            · exact ok_root_10_1_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_10_1_10_b1_b10
            · exact ok_root_10_1_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_10_1_10_b1_b12
            · exact ok_root_10_1_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_10_1_10_b1_b14
            · exact ok_root_10_1_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_10_1_10_b1_b16
            · exact ok_root_10_1_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_10_1_10_b1_b18
            · exact ok_root_10_1_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_10_1_10_b1_b20
            · exact ok_root_10_1_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_10_1_10_b1_b22
            · exact ok_root_10_1_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
            · exact ok_root_10_1_10_b1_b24
            · exact ok_root_10_1_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_10_1_10_b1_b26
            · exact ok_root_10_1_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_10_1_10_b1_b28
            · exact ok_root_10_1_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_10_1_10_b1_b30
            · exact ok_root_10_1_10_b1_b31

private theorem ok_root_10_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_10.l suffix1554 = some suffix1698 := by decide +kernel

private theorem ok_root_10_1_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix1699 = some suffix1732 := by decide +kernel

private theorem ok_root_10_1_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix1732 = some suffix1764 := by decide +kernel

private theorem ok_root_10_1_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix1764 = some suffix1790 := by decide +kernel

private theorem ok_root_10_1_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix1790 = some suffix1804 := by decide +kernel

private theorem ok_root_10_1_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix1804 = some suffix1837 := by decide +kernel

private theorem ok_root_10_1_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix1837 = some suffix1868 := by decide +kernel

private theorem ok_root_10_1_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix1868 = some suffix1901 := by decide +kernel

private theorem ok_root_10_1_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix1901 = some suffix1928 := by decide +kernel

private theorem ok_root_10_1_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix1928 = some suffix1929 := by decide +kernel

private theorem ok_root_10_1_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix1929 = some suffix1962 := by decide +kernel

private theorem ok_root_10_1_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix1962 = some suffix1963 := by decide +kernel

private theorem ok_root_10_1_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix1963 = some suffix1964 := by decide +kernel

private theorem ok_root_10_1_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix1964 = some suffix1994 := by decide +kernel

private theorem ok_root_10_1_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix1994 = some suffix2026 := by decide +kernel

private theorem ok_root_10_1_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix2026 = some suffix2056 := by decide +kernel

private theorem ok_root_10_1_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix2056 = some suffix2089 := by decide +kernel

private theorem ok_root_10_1_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix2089 = some suffix2122 := by decide +kernel

private theorem ok_root_10_1_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix2122 = some suffix2155 := by decide +kernel

private theorem ok_root_10_1_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix2155 = some suffix2188 := by decide +kernel

private theorem ok_root_10_1_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix2188 = some suffix2220 := by decide +kernel

private theorem ok_root_10_1_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix2220 = some suffix2253 := by decide +kernel

private theorem ok_root_10_1_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix2253 = some suffix2286 := by decide +kernel

private theorem ok_root_10_1_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix2286 = some suffix2319 := by decide +kernel

private theorem ok_root_10_1_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix2319 = some suffix2352 := by decide +kernel

private theorem ok_root_10_1_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix2352 = some suffix2385 := by decide +kernel

private theorem ok_root_10_1_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix2385 = some suffix2418 := by decide +kernel

private theorem ok_root_10_1_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix2418 = some suffix2451 := by decide +kernel

private theorem ok_root_10_1_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix2451 = some suffix2484 := by decide +kernel

private theorem ok_root_10_1_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix2484 = some suffix2517 := by decide +kernel

private theorem ok_root_10_1_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix2517 = some suffix2550 := by decide +kernel

private theorem ok_root_10_1_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix2550 = some suffix2583 := by decide +kernel

private theorem ok_root_10_1_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix2583 = some suffix2616 := by decide +kernel

private theorem ok_root_10_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_10.r suffix1698 = some suffix2616 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.l T4_1.r T5_10.r suffix1699 = some suffix2616
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
            · exact ok_root_10_1_10_b3_b0
            · exact ok_root_10_1_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1790)
            · exact ok_root_10_1_10_b3_b2
            · exact ok_root_10_1_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_10_1_10_b3_b4
            · exact ok_root_10_1_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
            · exact ok_root_10_1_10_b3_b6
            · exact ok_root_10_1_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
            · exact ok_root_10_1_10_b3_b8
            · exact ok_root_10_1_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_10_1_10_b3_b10
            · exact ok_root_10_1_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1994)
            · exact ok_root_10_1_10_b3_b12
            · exact ok_root_10_1_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2056)
            · exact ok_root_10_1_10_b3_b14
            · exact ok_root_10_1_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_10_1_10_b3_b16
            · exact ok_root_10_1_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
            · exact ok_root_10_1_10_b3_b18
            · exact ok_root_10_1_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_10_1_10_b3_b20
            · exact ok_root_10_1_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_10_1_10_b3_b22
            · exact ok_root_10_1_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2385)
            · exact ok_root_10_1_10_b3_b24
            · exact ok_root_10_1_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2451)
            · exact ok_root_10_1_10_b3_b26
            · exact ok_root_10_1_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
            · exact ok_root_10_1_10_b3_b28
            · exact ok_root_10_1_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_10_1_10_b3_b30
            · exact ok_root_10_1_10_b3_b31

private theorem ok_root_10_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_10.l suffix2616 = some suffix2621 := by decide +kernel

private theorem ok_root_10_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_10.r suffix2621 = some suffix2739 := by decide +kernel

private theorem ok_root_10_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_10.l suffix2739 = some suffix2748 := by decide +kernel

private theorem ok_root_10_1_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_10_1_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r suffix2750 = some suffix2759 := by decide +kernel

private theorem ok_root_10_1_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_10_1_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r suffix2760 = some suffix2770 := by decide +kernel

private theorem ok_root_10_1_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l suffix2770 = some suffix2770 := by decide +kernel

private theorem ok_root_10_1_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r suffix2770 = some suffix2770 := by decide +kernel

private theorem ok_root_10_1_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l suffix2770 = some suffix2770 := by decide +kernel

private theorem ok_root_10_1_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r suffix2770 = some suffix2770 := by decide +kernel

private theorem ok_root_10_1_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l suffix2770 = some suffix2771 := by decide +kernel

private theorem ok_root_10_1_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r suffix2771 = some suffix2772 := by decide +kernel

private theorem ok_root_10_1_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l suffix2772 = some suffix2783 := by decide +kernel

private theorem ok_root_10_1_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.r suffix2783 = some suffix2784 := by decide +kernel

private theorem ok_root_10_1_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.l suffix2784 = some suffix2784 := by decide +kernel

private theorem ok_root_10_1_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.r suffix2784 = some suffix2784 := by decide +kernel

private theorem ok_root_10_1_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.l suffix2784 = some suffix2784 := by decide +kernel

private theorem ok_root_10_1_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r suffix2784 = some suffix2785 := by decide +kernel

private theorem ok_root_10_1_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l suffix2785 = some suffix2818 := by decide +kernel

private theorem ok_root_10_1_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r suffix2818 = some suffix2849 := by decide +kernel

private theorem ok_root_10_1_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l suffix2849 = some suffix2881 := by decide +kernel

private theorem ok_root_10_1_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r suffix2881 = some suffix2913 := by decide +kernel

private theorem ok_root_10_1_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l suffix2913 = some suffix2914 := by decide +kernel

private theorem ok_root_10_1_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r suffix2914 = some suffix2915 := by decide +kernel

private theorem ok_root_10_1_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l suffix2915 = some suffix2916 := by decide +kernel

private theorem ok_root_10_1_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r suffix2916 = some suffix2917 := by decide +kernel

private theorem ok_root_10_1_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l suffix2917 = some suffix2948 := by decide +kernel

private theorem ok_root_10_1_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r suffix2948 = some suffix2981 := by decide +kernel

private theorem ok_root_10_1_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l suffix2981 = some suffix3012 := by decide +kernel

private theorem ok_root_10_1_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.r suffix3012 = some suffix3045 := by decide +kernel

private theorem ok_root_10_1_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.l suffix3045 = some suffix3046 := by decide +kernel

private theorem ok_root_10_1_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.r suffix3046 = some suffix3047 := by decide +kernel

private theorem ok_root_10_1_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.l suffix3047 = some suffix3048 := by decide +kernel

private theorem ok_root_10_1_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_10.r suffix2748 = some suffix3049 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.r T4_1.r T5_10.r suffix2749 = some suffix3049
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2785)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_10_1_10_b7_b0
            · exact ok_root_10_1_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_10_1_10_b7_b2
            · exact ok_root_10_1_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_1_10_b7_b4
            · exact ok_root_10_1_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_1_10_b7_b6
            · exact ok_root_10_1_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
            · exact ok_root_10_1_10_b7_b8
            · exact ok_root_10_1_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2783)
            · exact ok_root_10_1_10_b7_b10
            · exact ok_root_10_1_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
            · exact ok_root_10_1_10_b7_b12
            · exact ok_root_10_1_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
            · exact ok_root_10_1_10_b7_b14
            · exact ok_root_10_1_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_10_1_10_b7_b16
            · exact ok_root_10_1_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_10_1_10_b7_b18
            · exact ok_root_10_1_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_10_1_10_b7_b20
            · exact ok_root_10_1_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
            · exact ok_root_10_1_10_b7_b22
            · exact ok_root_10_1_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2948)
            · exact ok_root_10_1_10_b7_b24
            · exact ok_root_10_1_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_10_1_10_b7_b26
            · exact ok_root_10_1_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3046)
            · exact ok_root_10_1_10_b7_b28
            · exact ok_root_10_1_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_10_1_10_b7_b30
            · exact ok_root_10_1_10_b7_b31

private theorem ok_root_10_1_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.l suffix3049 = some suffix3050 := by decide +kernel

private theorem ok_root_10_1_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_10.r suffix3050 = some suffix3082 := by decide +kernel

private theorem ok_root_10_1_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.l suffix3082 = some suffix3085 := by decide +kernel

private theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_10.r suffix3085 = some suffix3258 := by decide +kernel

private theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.l suffix3258 = some suffix3258 := by decide +kernel

private theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_10.r suffix3258 = some suffix3261 := by decide +kernel

private theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.l suffix3261 = some suffix3262 := by decide +kernel

private theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_10.r suffix3262 = some suffix3334 := by decide +kernel

private theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.l suffix3334 = some suffix3436 := by decide +kernel

private theorem ok_root_10_1_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix3437 = some suffix3470 := by decide +kernel

private theorem ok_root_10_1_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix3470 = some suffix3502 := by decide +kernel

private theorem ok_root_10_1_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix3502 = some suffix3535 := by decide +kernel

private theorem ok_root_10_1_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix3535 = some suffix3568 := by decide +kernel

private theorem ok_root_10_1_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix3568 = some suffix3601 := by decide +kernel

private theorem ok_root_10_1_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix3601 = some suffix3634 := by decide +kernel

private theorem ok_root_10_1_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix3634 = some suffix3667 := by decide +kernel

private theorem ok_root_10_1_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix3667 = some suffix3700 := by decide +kernel

private theorem ok_root_10_1_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix3700 = some suffix3721 := by decide +kernel

private theorem ok_root_10_1_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix3721 = some suffix3748 := by decide +kernel

private theorem ok_root_10_1_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix3748 = some suffix3781 := by decide +kernel

private theorem ok_root_10_1_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix3781 = some suffix3814 := by decide +kernel

private theorem ok_root_10_1_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix3814 = some suffix3840 := by decide +kernel

private theorem ok_root_10_1_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix3840 = some suffix3872 := by decide +kernel

private theorem ok_root_10_1_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix3872 = some suffix3905 := by decide +kernel

private theorem ok_root_10_1_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix3905 = some suffix3938 := by decide +kernel

private theorem ok_root_10_1_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix3938 = some suffix3955 := by decide +kernel

private theorem ok_root_10_1_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix3955 = some suffix3972 := by decide +kernel

private theorem ok_root_10_1_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix3972 = some suffix4000 := by decide +kernel

private theorem ok_root_10_1_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix4000 = some suffix4032 := by decide +kernel

private theorem ok_root_10_1_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix4032 = some suffix4061 := by decide +kernel

private theorem ok_root_10_1_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix4061 = some suffix4091 := by decide +kernel

private theorem ok_root_10_1_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix4091 = some suffix4124 := by decide +kernel

private theorem ok_root_10_1_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix4124 = some suffix4157 := by decide +kernel

private theorem ok_root_10_1_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix4157 = some suffix4158 := by decide +kernel

private theorem ok_root_10_1_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix4158 = some suffix4175 := by decide +kernel

private theorem ok_root_10_1_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix4175 = some suffix4199 := by decide +kernel

private theorem ok_root_10_1_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix4199 = some suffix4232 := by decide +kernel

private theorem ok_root_10_1_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix4232 = some suffix4255 := by decide +kernel

private theorem ok_root_10_1_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix4255 = some suffix4288 := by decide +kernel

private theorem ok_root_10_1_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix4288 = some suffix4321 := by decide +kernel

private theorem ok_root_10_1_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix4321 = some suffix4354 := by decide +kernel

private theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.r suffix3436 = some suffix4354 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.l T5_10.r suffix3437 = some suffix4354
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
            · exact ok_root_10_1_10_b17_b0
            · exact ok_root_10_1_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_10_1_10_b17_b2
            · exact ok_root_10_1_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_10_1_10_b17_b4
            · exact ok_root_10_1_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_10_1_10_b17_b6
            · exact ok_root_10_1_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3721)
            · exact ok_root_10_1_10_b17_b8
            · exact ok_root_10_1_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3781)
            · exact ok_root_10_1_10_b17_b10
            · exact ok_root_10_1_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3840)
            · exact ok_root_10_1_10_b17_b12
            · exact ok_root_10_1_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3905)
            · exact ok_root_10_1_10_b17_b14
            · exact ok_root_10_1_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3955)
            · exact ok_root_10_1_10_b17_b16
            · exact ok_root_10_1_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4000)
            · exact ok_root_10_1_10_b17_b18
            · exact ok_root_10_1_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
            · exact ok_root_10_1_10_b17_b20
            · exact ok_root_10_1_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
            · exact ok_root_10_1_10_b17_b22
            · exact ok_root_10_1_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
            · exact ok_root_10_1_10_b17_b24
            · exact ok_root_10_1_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4199)
            · exact ok_root_10_1_10_b17_b26
            · exact ok_root_10_1_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_10_1_10_b17_b28
            · exact ok_root_10_1_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_10_1_10_b17_b30
            · exact ok_root_10_1_10_b17_b31

private theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.l suffix4354 = some suffix4425 := by decide +kernel

private theorem ok_root_10_1_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4426 = some suffix4459 := by decide +kernel

private theorem ok_root_10_1_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4459 = some suffix4492 := by decide +kernel

private theorem ok_root_10_1_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4492 = some suffix4521 := by decide +kernel

private theorem ok_root_10_1_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix4521 = some suffix4554 := by decide +kernel

private theorem ok_root_10_1_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix4554 = some suffix4587 := by decide +kernel

private theorem ok_root_10_1_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix4587 = some suffix4620 := by decide +kernel

private theorem ok_root_10_1_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix4620 = some suffix4653 := by decide +kernel

private theorem ok_root_10_1_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix4653 = some suffix4686 := by decide +kernel

private theorem ok_root_10_1_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix4686 = some suffix4719 := by decide +kernel

private theorem ok_root_10_1_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix4719 = some suffix4752 := by decide +kernel

private theorem ok_root_10_1_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix4752 = some suffix4781 := by decide +kernel

private theorem ok_root_10_1_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix4781 = some suffix4814 := by decide +kernel

private theorem ok_root_10_1_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix4814 = some suffix4847 := by decide +kernel

private theorem ok_root_10_1_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix4847 = some suffix4880 := by decide +kernel

private theorem ok_root_10_1_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix4880 = some suffix4913 := by decide +kernel

private theorem ok_root_10_1_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4913 = some suffix4946 := by decide +kernel

private theorem ok_root_10_1_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4946 = some suffix4966 := by decide +kernel

private theorem ok_root_10_1_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4966 = some suffix4999 := by decide +kernel

private theorem ok_root_10_1_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4999 = some suffix5009 := by decide +kernel

private theorem ok_root_10_1_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_10.r.r suffix5009 = some suffix5032 := by decide +kernel

private theorem ok_root_10_1_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.l suffix5032 = some suffix5065 := by decide +kernel

private theorem ok_root_10_1_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_10.r.r suffix5065 = some suffix5098 := by decide +kernel

private theorem ok_root_10_1_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.l suffix5098 = some suffix5122 := by decide +kernel

private theorem ok_root_10_1_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_10.r.r suffix5122 = some suffix5155 := by decide +kernel

private theorem ok_root_10_1_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.l suffix5155 = some suffix5179 := by decide +kernel

private theorem ok_root_10_1_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_10.r.r suffix5179 = some suffix5212 := by decide +kernel

private theorem ok_root_10_1_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.l suffix5212 = some suffix5213 := by decide +kernel

private theorem ok_root_10_1_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_10.r.r suffix5213 = some suffix5244 := by decide +kernel

private theorem ok_root_10_1_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.l suffix5244 = some suffix5277 := by decide +kernel

private theorem ok_root_10_1_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_10.r.r suffix5277 = some suffix5310 := by decide +kernel

private theorem ok_root_10_1_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.l suffix5310 = some suffix5338 := by decide +kernel

private theorem ok_root_10_1_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_10.r.r suffix5338 = some suffix5371 := by decide +kernel

private theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.r suffix4425 = some suffix5371 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.r T5_10.r suffix4426 = some suffix5371
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_10_1_10_b19_b0
            · exact ok_root_10_1_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_10_1_10_b19_b2
            · exact ok_root_10_1_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_10_1_10_b19_b4
            · exact ok_root_10_1_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
            · exact ok_root_10_1_10_b19_b6
            · exact ok_root_10_1_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
            · exact ok_root_10_1_10_b19_b8
            · exact ok_root_10_1_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_10_1_10_b19_b10
            · exact ok_root_10_1_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_10_1_10_b19_b12
            · exact ok_root_10_1_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_10_1_10_b19_b14
            · exact ok_root_10_1_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
            · exact ok_root_10_1_10_b19_b16
            · exact ok_root_10_1_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_1_10_b19_b18
            · exact ok_root_10_1_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
            · exact ok_root_10_1_10_b19_b20
            · exact ok_root_10_1_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_10_1_10_b19_b22
            · exact ok_root_10_1_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
            · exact ok_root_10_1_10_b19_b24
            · exact ok_root_10_1_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
            · exact ok_root_10_1_10_b19_b26
            · exact ok_root_10_1_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
            · exact ok_root_10_1_10_b19_b28
            · exact ok_root_10_1_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_10_1_10_b19_b30
            · exact ok_root_10_1_10_b19_b31

private theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.l suffix5371 = some suffix5381 := by decide +kernel

private theorem ok_root_10_1_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l suffix5382 = some suffix5405 := by decide +kernel

private theorem ok_root_10_1_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r suffix5405 = some suffix5427 := by decide +kernel

private theorem ok_root_10_1_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l suffix5427 = some suffix5460 := by decide +kernel

private theorem ok_root_10_1_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r suffix5460 = some suffix5493 := by decide +kernel

private theorem ok_root_10_1_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l suffix5493 = some suffix5494 := by decide +kernel

private theorem ok_root_10_1_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r suffix5494 = some suffix5495 := by decide +kernel

private theorem ok_root_10_1_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l suffix5495 = some suffix5496 := by decide +kernel

private theorem ok_root_10_1_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r suffix5496 = some suffix5497 := by decide +kernel

private theorem ok_root_10_1_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l suffix5497 = some suffix5507 := by decide +kernel

private theorem ok_root_10_1_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r suffix5507 = some suffix5525 := by decide +kernel

private theorem ok_root_10_1_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l suffix5525 = some suffix5555 := by decide +kernel

private theorem ok_root_10_1_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r suffix5555 = some suffix5588 := by decide +kernel

private theorem ok_root_10_1_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l suffix5588 = some suffix5588 := by decide +kernel

private theorem ok_root_10_1_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r suffix5588 = some suffix5589 := by decide +kernel

private theorem ok_root_10_1_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l suffix5589 = some suffix5590 := by decide +kernel

private theorem ok_root_10_1_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r suffix5590 = some suffix5591 := by decide +kernel

private theorem ok_root_10_1_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.l suffix5591 = some suffix5611 := by decide +kernel

private theorem ok_root_10_1_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.l T5_10.r.r suffix5611 = some suffix5635 := by decide +kernel

private theorem ok_root_10_1_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.l suffix5635 = some suffix5667 := by decide +kernel

private theorem ok_root_10_1_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.l.r T5_10.r.r suffix5667 = some suffix5700 := by decide +kernel

private theorem ok_root_10_1_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.l suffix5700 = some suffix5701 := by decide +kernel

private theorem ok_root_10_1_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.l T5_10.r.r suffix5701 = some suffix5702 := by decide +kernel

private theorem ok_root_10_1_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.l suffix5702 = some suffix5703 := by decide +kernel

private theorem ok_root_10_1_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.l.r T5_10.r.r suffix5703 = some suffix5704 := by decide +kernel

private theorem ok_root_10_1_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.l suffix5704 = some suffix5716 := by decide +kernel

private theorem ok_root_10_1_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.l T5_10.r.r suffix5716 = some suffix5741 := by decide +kernel

private theorem ok_root_10_1_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.l suffix5741 = some suffix5772 := by decide +kernel

private theorem ok_root_10_1_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.l.r T5_10.r.r suffix5772 = some suffix5805 := by decide +kernel

private theorem ok_root_10_1_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.l suffix5805 = some suffix5806 := by decide +kernel

private theorem ok_root_10_1_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.l T5_10.r.r suffix5806 = some suffix5807 := by decide +kernel

private theorem ok_root_10_1_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.l suffix5807 = some suffix5808 := by decide +kernel

private theorem ok_root_10_1_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.l.r T5_10.r.r suffix5808 = some suffix5809 := by decide +kernel

private theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.r suffix5381 = some suffix5809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.r T4_1.l T5_10.r suffix5382 = some suffix5809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
            · exact ok_root_10_1_10_b21_b0
            · exact ok_root_10_1_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
            · exact ok_root_10_1_10_b21_b2
            · exact ok_root_10_1_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5494)
            · exact ok_root_10_1_10_b21_b4
            · exact ok_root_10_1_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5496)
            · exact ok_root_10_1_10_b21_b6
            · exact ok_root_10_1_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_1_10_b21_b8
            · exact ok_root_10_1_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
            · exact ok_root_10_1_10_b21_b10
            · exact ok_root_10_1_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5588)
            · exact ok_root_10_1_10_b21_b12
            · exact ok_root_10_1_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5590)
            · exact ok_root_10_1_10_b21_b14
            · exact ok_root_10_1_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_10_1_10_b21_b16
            · exact ok_root_10_1_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_10_1_10_b21_b18
            · exact ok_root_10_1_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5701)
            · exact ok_root_10_1_10_b21_b20
            · exact ok_root_10_1_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
            · exact ok_root_10_1_10_b21_b22
            · exact ok_root_10_1_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_10_1_10_b21_b24
            · exact ok_root_10_1_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
            · exact ok_root_10_1_10_b21_b26
            · exact ok_root_10_1_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
            · exact ok_root_10_1_10_b21_b28
            · exact ok_root_10_1_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_10_1_10_b21_b30
            · exact ok_root_10_1_10_b21_b31

private theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_10.l suffix5809 = some suffix5819 := by decide +kernel

private theorem ok_root_10_1_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l suffix5820 = some suffix5853 := by decide +kernel

private theorem ok_root_10_1_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r suffix5853 = some suffix5886 := by decide +kernel

private theorem ok_root_10_1_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l suffix5886 = some suffix5915 := by decide +kernel

private theorem ok_root_10_1_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r suffix5915 = some suffix5948 := by decide +kernel

private theorem ok_root_10_1_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l suffix5948 = some suffix5949 := by decide +kernel

private theorem ok_root_10_1_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r suffix5949 = some suffix5950 := by decide +kernel

private theorem ok_root_10_1_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l suffix5950 = some suffix5951 := by decide +kernel

private theorem ok_root_10_1_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r suffix5951 = some suffix5952 := by decide +kernel

private theorem ok_root_10_1_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l suffix5952 = some suffix5985 := by decide +kernel

private theorem ok_root_10_1_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r suffix5985 = some suffix6018 := by decide +kernel

private theorem ok_root_10_1_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l suffix6018 = some suffix6051 := by decide +kernel

private theorem ok_root_10_1_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.r suffix6051 = some suffix6084 := by decide +kernel

private theorem ok_root_10_1_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.l suffix6084 = some suffix6085 := by decide +kernel

private theorem ok_root_10_1_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.r suffix6085 = some suffix6086 := by decide +kernel

private theorem ok_root_10_1_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.l suffix6086 = some suffix6087 := by decide +kernel

private theorem ok_root_10_1_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r suffix6087 = some suffix6088 := by decide +kernel

private theorem ok_root_10_1_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.l suffix6088 = some suffix6120 := by decide +kernel

private theorem ok_root_10_1_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_10.r.r suffix6120 = some suffix6153 := by decide +kernel

private theorem ok_root_10_1_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.l suffix6153 = some suffix6169 := by decide +kernel

private theorem ok_root_10_1_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_10.r.r suffix6169 = some suffix6199 := by decide +kernel

private theorem ok_root_10_1_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.l suffix6199 = some suffix6200 := by decide +kernel

private theorem ok_root_10_1_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_10.r.r suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_10_1_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.l suffix6201 = some suffix6202 := by decide +kernel

private theorem ok_root_10_1_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_10.r.r suffix6202 = some suffix6203 := by decide +kernel

private theorem ok_root_10_1_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.l suffix6203 = some suffix6236 := by decide +kernel

private theorem ok_root_10_1_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_10.r.r suffix6236 = some suffix6269 := by decide +kernel

private theorem ok_root_10_1_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.l suffix6269 = some suffix6297 := by decide +kernel

private theorem ok_root_10_1_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_10.r.r suffix6297 = some suffix6330 := by decide +kernel

private theorem ok_root_10_1_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.l suffix6330 = some suffix6331 := by decide +kernel

private theorem ok_root_10_1_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_10.r.r suffix6331 = some suffix6332 := by decide +kernel

private theorem ok_root_10_1_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.l suffix6332 = some suffix6333 := by decide +kernel

private theorem ok_root_10_1_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_10.r.r suffix6333 = some suffix6334 := by decide +kernel

private theorem ok_root_10_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_10.r suffix5819 = some suffix6334 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.r T4_1.r T5_10.r suffix5820 = some suffix6334
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5853)
            · exact ok_root_10_1_10_b23_b0
            · exact ok_root_10_1_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5915)
            · exact ok_root_10_1_10_b23_b2
            · exact ok_root_10_1_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5949)
            · exact ok_root_10_1_10_b23_b4
            · exact ok_root_10_1_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5951)
            · exact ok_root_10_1_10_b23_b6
            · exact ok_root_10_1_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5985)
            · exact ok_root_10_1_10_b23_b8
            · exact ok_root_10_1_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
            · exact ok_root_10_1_10_b23_b10
            · exact ok_root_10_1_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6085)
            · exact ok_root_10_1_10_b23_b12
            · exact ok_root_10_1_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6087)
            · exact ok_root_10_1_10_b23_b14
            · exact ok_root_10_1_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6120)
            · exact ok_root_10_1_10_b23_b16
            · exact ok_root_10_1_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_10_1_10_b23_b18
            · exact ok_root_10_1_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
            · exact ok_root_10_1_10_b23_b20
            · exact ok_root_10_1_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
            · exact ok_root_10_1_10_b23_b22
            · exact ok_root_10_1_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
            · exact ok_root_10_1_10_b23_b24
            · exact ok_root_10_1_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6297)
            · exact ok_root_10_1_10_b23_b26
            · exact ok_root_10_1_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6331)
            · exact ok_root_10_1_10_b23_b28
            · exact ok_root_10_1_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_10_1_10_b23_b30
            · exact ok_root_10_1_10_b23_b31

private theorem ok_root_10_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_10.l suffix6334 = some suffix6335 := by decide +kernel

private theorem ok_root_10_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_10.r suffix6335 = some suffix6487 := by decide +kernel

private theorem ok_root_10_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_10.l suffix6487 = some suffix6488 := by decide +kernel

private theorem ok_root_10_1_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_10.r.l suffix6489 = some suffix6490 := by decide +kernel

private theorem ok_root_10_1_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_10.r.r suffix6490 = some suffix6523 := by decide +kernel

private theorem ok_root_10_1_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_10.r.l suffix6523 = some suffix6524 := by decide +kernel

private theorem ok_root_10_1_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_10.r.r suffix6524 = some suffix6557 := by decide +kernel

private theorem ok_root_10_1_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_10.r.l suffix6557 = some suffix6558 := by decide +kernel

private theorem ok_root_10_1_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_10.r.r suffix6558 = some suffix6591 := by decide +kernel

private theorem ok_root_10_1_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_10.r.l suffix6591 = some suffix6592 := by decide +kernel

private theorem ok_root_10_1_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_10.r.r suffix6592 = some suffix6625 := by decide +kernel

private theorem ok_root_10_1_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_10.r.l suffix6625 = some suffix6625 := by decide +kernel

private theorem ok_root_10_1_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_10.r.r suffix6625 = some suffix6626 := by decide +kernel

private theorem ok_root_10_1_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_10.r.l suffix6626 = some suffix6626 := by decide +kernel

private theorem ok_root_10_1_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_10.r.r suffix6626 = some suffix6627 := by decide +kernel

private theorem ok_root_10_1_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_10.r.l suffix6627 = some suffix6628 := by decide +kernel

private theorem ok_root_10_1_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_10.r.r suffix6628 = some suffix6629 := by decide +kernel

private theorem ok_root_10_1_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_10.r.l suffix6629 = some suffix6630 := by decide +kernel

private theorem ok_root_10_1_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix6630 = some suffix6631 := by decide +kernel

private theorem ok_root_10_1_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_10.r.l suffix6631 = some suffix6632 := by decide +kernel

private theorem ok_root_10_1_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_10.r.r suffix6632 = some suffix6663 := by decide +kernel

private theorem ok_root_10_1_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_10.r.l suffix6663 = some suffix6664 := by decide +kernel

private theorem ok_root_10_1_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_10.r.r suffix6664 = some suffix6689 := by decide +kernel

private theorem ok_root_10_1_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_10.r.l suffix6689 = some suffix6690 := by decide +kernel

private theorem ok_root_10_1_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_10.r.r suffix6690 = some suffix6723 := by decide +kernel

private theorem ok_root_10_1_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_10.r.l suffix6723 = some suffix6724 := by decide +kernel

private theorem ok_root_10_1_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_10.r.r suffix6724 = some suffix6757 := by decide +kernel

private theorem ok_root_10_1_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_10.r.l suffix6757 = some suffix6757 := by decide +kernel

private theorem ok_root_10_1_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_10.r.r suffix6757 = some suffix6758 := by decide +kernel

private theorem ok_root_10_1_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_10.r.l suffix6758 = some suffix6758 := by decide +kernel

private theorem ok_root_10_1_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_10.r.r suffix6758 = some suffix6759 := by decide +kernel

private theorem ok_root_10_1_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_10.r.l suffix6759 = some suffix6760 := by decide +kernel

private theorem ok_root_10_1_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_10.r.r suffix6760 = some suffix6761 := by decide +kernel

private theorem ok_root_10_1_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_10.r.l suffix6761 = some suffix6762 := by decide +kernel

private theorem ok_root_10_1_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix6762 = some suffix6763 := by decide +kernel

private theorem ok_root_10_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_10.r suffix6488 = some suffix6763 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_1.r T5_10.r suffix6489 = some suffix6763
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
            · exact ok_root_10_1_10_b27_b0
            · exact ok_root_10_1_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
            · exact ok_root_10_1_10_b27_b2
            · exact ok_root_10_1_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
            · exact ok_root_10_1_10_b27_b4
            · exact ok_root_10_1_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6592)
            · exact ok_root_10_1_10_b27_b6
            · exact ok_root_10_1_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6625)
            · exact ok_root_10_1_10_b27_b8
            · exact ok_root_10_1_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6626)
            · exact ok_root_10_1_10_b27_b10
            · exact ok_root_10_1_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6628)
            · exact ok_root_10_1_10_b27_b12
            · exact ok_root_10_1_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
            · exact ok_root_10_1_10_b27_b14
            · exact ok_root_10_1_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
            · exact ok_root_10_1_10_b27_b16
            · exact ok_root_10_1_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6664)
            · exact ok_root_10_1_10_b27_b18
            · exact ok_root_10_1_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_10_1_10_b27_b20
            · exact ok_root_10_1_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6724)
            · exact ok_root_10_1_10_b27_b22
            · exact ok_root_10_1_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6757)
            · exact ok_root_10_1_10_b27_b24
            · exact ok_root_10_1_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_10_1_10_b27_b26
            · exact ok_root_10_1_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6760)
            · exact ok_root_10_1_10_b27_b28
            · exact ok_root_10_1_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6762)
            · exact ok_root_10_1_10_b27_b30
            · exact ok_root_10_1_10_b27_b31

private theorem ok_root_10_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_10.l suffix6763 = some suffix6764 := by decide +kernel

private theorem ok_root_10_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_10.r suffix6764 = some suffix6845 := by decide +kernel

private theorem ok_root_10_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_10.l suffix6845 = some suffix6846 := by decide +kernel

private theorem ok_root_10_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_10.r suffix6846 = some suffix7003 := by decide +kernel

private theorem ok_root_10_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_10.v) T1_4 T2_3 T3_10 T4_1 T5_10 suffix866 = some suffix7003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_1 T5_10 suffix867 = some suffix7003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix968)
            · exact ok_root_10_1_10_b0
            · exact ok_root_10_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_10_1_10_b2
            · exact ok_root_10_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
            · exact ok_root_10_1_10_b4
            · exact ok_root_10_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
            · exact ok_root_10_1_10_b6
            · exact ok_root_10_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
            · exact ok_root_10_1_10_b8
            · exact ok_root_10_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
            · exact ok_root_10_1_10_b10
            · exact ok_root_10_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_10_1_10_b12
            · exact ok_root_10_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3262)
            · exact ok_root_10_1_10_b14
            · exact ok_root_10_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_10_1_10_b16
            · exact ok_root_10_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4425)
            · exact ok_root_10_1_10_b18
            · exact ok_root_10_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
            · exact ok_root_10_1_10_b20
            · exact ok_root_10_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
            · exact ok_root_10_1_10_b22
            · exact ok_root_10_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
            · exact ok_root_10_1_10_b24
            · exact ok_root_10_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
            · exact ok_root_10_1_10_b26
            · exact ok_root_10_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6764)
            · exact ok_root_10_1_10_b28
            · exact ok_root_10_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6846)
            · exact ok_root_10_1_10_b30
            · exact ok_root_10_1_10_b31

private theorem ok_root_10_1_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.l suffix7004 = some suffix7107 := by decide +kernel

private theorem ok_root_10_1_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_11.r suffix7107 = some suffix7108 := by decide +kernel

private theorem ok_root_10_1_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7109 = some suffix7110 := by decide +kernel

private theorem ok_root_10_1_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7110 = some suffix7110 := by decide +kernel

private theorem ok_root_10_1_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7110 = some suffix7111 := by decide +kernel

private theorem ok_root_10_1_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7111 = some suffix7111 := by decide +kernel

private theorem ok_root_10_1_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7111 = some suffix7112 := by decide +kernel

private theorem ok_root_10_1_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7112 = some suffix7112 := by decide +kernel

private theorem ok_root_10_1_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7112 = some suffix7113 := by decide +kernel

private theorem ok_root_10_1_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7113 = some suffix7113 := by decide +kernel

private theorem ok_root_10_1_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7113 = some suffix7114 := by decide +kernel

private theorem ok_root_10_1_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7114 = some suffix7115 := by decide +kernel

private theorem ok_root_10_1_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7115 = some suffix7116 := by decide +kernel

private theorem ok_root_10_1_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7116 = some suffix7117 := by decide +kernel

private theorem ok_root_10_1_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7117 = some suffix7134 := by decide +kernel

private theorem ok_root_10_1_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7134 = some suffix7135 := by decide +kernel

private theorem ok_root_10_1_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7135 = some suffix7156 := by decide +kernel

private theorem ok_root_10_1_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7156 = some suffix7157 := by decide +kernel

private theorem ok_root_10_1_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7157 = some suffix7158 := by decide +kernel

private theorem ok_root_10_1_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7158 = some suffix7159 := by decide +kernel

private theorem ok_root_10_1_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7159 = some suffix7160 := by decide +kernel

private theorem ok_root_10_1_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7160 = some suffix7161 := by decide +kernel

private theorem ok_root_10_1_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7161 = some suffix7192 := by decide +kernel

private theorem ok_root_10_1_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7192 = some suffix7193 := by decide +kernel

private theorem ok_root_10_1_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7193 = some suffix7220 := by decide +kernel

private theorem ok_root_10_1_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7220 = some suffix7221 := by decide +kernel

private theorem ok_root_10_1_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7221 = some suffix7254 := by decide +kernel

private theorem ok_root_10_1_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7254 = some suffix7255 := by decide +kernel

private theorem ok_root_10_1_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7255 = some suffix7287 := by decide +kernel

private theorem ok_root_10_1_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7287 = some suffix7288 := by decide +kernel

private theorem ok_root_10_1_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7288 = some suffix7321 := by decide +kernel

private theorem ok_root_10_1_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7321 = some suffix7340 := by decide +kernel

private theorem ok_root_10_1_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7340 = some suffix7373 := by decide +kernel

private theorem ok_root_10_1_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7373 = some suffix7393 := by decide +kernel

private theorem ok_root_10_1_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.l suffix7108 = some suffix7393 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.l suffix7109 = some suffix7393
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7157)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7110)
            · exact ok_root_10_1_11_b2_b0
            · exact ok_root_10_1_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
            · exact ok_root_10_1_11_b2_b2
            · exact ok_root_10_1_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
            · exact ok_root_10_1_11_b2_b4
            · exact ok_root_10_1_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
            · exact ok_root_10_1_11_b2_b6
            · exact ok_root_10_1_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7114)
            · exact ok_root_10_1_11_b2_b8
            · exact ok_root_10_1_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7116)
            · exact ok_root_10_1_11_b2_b10
            · exact ok_root_10_1_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_10_1_11_b2_b12
            · exact ok_root_10_1_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7156)
            · exact ok_root_10_1_11_b2_b14
            · exact ok_root_10_1_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_10_1_11_b2_b16
            · exact ok_root_10_1_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7160)
            · exact ok_root_10_1_11_b2_b18
            · exact ok_root_10_1_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7192)
            · exact ok_root_10_1_11_b2_b20
            · exact ok_root_10_1_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7220)
            · exact ok_root_10_1_11_b2_b22
            · exact ok_root_10_1_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
            · exact ok_root_10_1_11_b2_b24
            · exact ok_root_10_1_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7287)
            · exact ok_root_10_1_11_b2_b26
            · exact ok_root_10_1_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_10_1_11_b2_b28
            · exact ok_root_10_1_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
            · exact ok_root_10_1_11_b2_b30
            · exact ok_root_10_1_11_b2_b31

private theorem ok_root_10_1_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_1.r T5_11.r suffix7393 = some suffix7394 := by decide +kernel

private theorem ok_root_10_1_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.l suffix7394 = some suffix7409 := by decide +kernel

private theorem ok_root_10_1_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.l T5_11.r suffix7409 = some suffix7409 := by decide +kernel

private theorem ok_root_10_1_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.l suffix7409 = some suffix7523 := by decide +kernel

private theorem ok_root_10_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_1.r T5_11.r suffix7523 = some suffix7524 := by decide +kernel

private theorem ok_root_10_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.l suffix7524 = some suffix7559 := by decide +kernel

private theorem ok_root_10_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_1.l T5_11.r suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_10_1_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7561 = some suffix7562 := by decide +kernel

private theorem ok_root_10_1_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7562 = some suffix7563 := by decide +kernel

private theorem ok_root_10_1_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7563 = some suffix7564 := by decide +kernel

private theorem ok_root_10_1_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7564 = some suffix7565 := by decide +kernel

private theorem ok_root_10_1_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7565 = some suffix7566 := by decide +kernel

private theorem ok_root_10_1_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7566 = some suffix7567 := by decide +kernel

private theorem ok_root_10_1_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7567 = some suffix7568 := by decide +kernel

private theorem ok_root_10_1_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7568 = some suffix7569 := by decide +kernel

private theorem ok_root_10_1_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7569 = some suffix7569 := by decide +kernel

private theorem ok_root_10_1_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7569 = some suffix7569 := by decide +kernel

private theorem ok_root_10_1_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7569 = some suffix7570 := by decide +kernel

private theorem ok_root_10_1_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7570 = some suffix7570 := by decide +kernel

private theorem ok_root_10_1_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7570 = some suffix7570 := by decide +kernel

private theorem ok_root_10_1_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7570 = some suffix7570 := by decide +kernel

private theorem ok_root_10_1_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7570 = some suffix7571 := by decide +kernel

private theorem ok_root_10_1_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7571 = some suffix7572 := by decide +kernel

private theorem ok_root_10_1_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix7572 = some suffix7604 := by decide +kernel

private theorem ok_root_10_1_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix7604 = some suffix7619 := by decide +kernel

private theorem ok_root_10_1_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix7619 = some suffix7652 := by decide +kernel

private theorem ok_root_10_1_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix7652 = some suffix7673 := by decide +kernel

private theorem ok_root_10_1_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix7673 = some suffix7706 := by decide +kernel

private theorem ok_root_10_1_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix7706 = some suffix7727 := by decide +kernel

private theorem ok_root_10_1_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix7727 = some suffix7760 := by decide +kernel

private theorem ok_root_10_1_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix7760 = some suffix7785 := by decide +kernel

private theorem ok_root_10_1_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix7785 = some suffix7786 := by decide +kernel

private theorem ok_root_10_1_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix7786 = some suffix7787 := by decide +kernel

private theorem ok_root_10_1_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix7787 = some suffix7788 := by decide +kernel

private theorem ok_root_10_1_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix7788 = some suffix7789 := by decide +kernel

private theorem ok_root_10_1_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix7789 = some suffix7790 := by decide +kernel

private theorem ok_root_10_1_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix7790 = some suffix7791 := by decide +kernel

private theorem ok_root_10_1_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix7791 = some suffix7816 := by decide +kernel

private theorem ok_root_10_1_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix7816 = some suffix7835 := by decide +kernel

private theorem ok_root_10_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_11.l suffix7560 = some suffix7835 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.r T3_10.l T4_1.r T5_11.l suffix7561 = some suffix7835
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7563)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
            · exact ok_root_10_1_11_b10_b0
            · exact ok_root_10_1_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
            · exact ok_root_10_1_11_b10_b2
            · exact ok_root_10_1_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
            · exact ok_root_10_1_11_b10_b4
            · exact ok_root_10_1_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7568)
            · exact ok_root_10_1_11_b10_b6
            · exact ok_root_10_1_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7569)
            · exact ok_root_10_1_11_b10_b8
            · exact ok_root_10_1_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_10_1_11_b10_b10
            · exact ok_root_10_1_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7570)
            · exact ok_root_10_1_11_b10_b12
            · exact ok_root_10_1_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_10_1_11_b10_b14
            · exact ok_root_10_1_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_10_1_11_b10_b16
            · exact ok_root_10_1_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7652)
            · exact ok_root_10_1_11_b10_b18
            · exact ok_root_10_1_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_10_1_11_b10_b20
            · exact ok_root_10_1_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
            · exact ok_root_10_1_11_b10_b22
            · exact ok_root_10_1_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
            · exact ok_root_10_1_11_b10_b24
            · exact ok_root_10_1_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_10_1_11_b10_b26
            · exact ok_root_10_1_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_10_1_11_b10_b28
            · exact ok_root_10_1_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
            · exact ok_root_10_1_11_b10_b30
            · exact ok_root_10_1_11_b10_b31

private theorem ok_root_10_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_1.r T5_11.r suffix7835 = some suffix7842 := by decide +kernel

private theorem ok_root_10_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_11.l suffix7842 = some suffix7851 := by decide +kernel

private theorem ok_root_10_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.r T4_1.l T5_11.r suffix7851 = some suffix7851 := by decide +kernel

private theorem ok_root_10_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_11.l suffix7851 = some suffix7971 := by decide +kernel

private theorem ok_root_10_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.r T4_1.r T5_11.r suffix7971 = some suffix7974 := by decide +kernel

private theorem ok_root_10_1_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_11.l.l suffix7975 = some suffix7976 := by decide +kernel

private theorem ok_root_10_1_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.l T5_11.l.r suffix7976 = some suffix7977 := by decide +kernel

private theorem ok_root_10_1_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_11.l.l suffix7977 = some suffix7978 := by decide +kernel

private theorem ok_root_10_1_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.l.r T5_11.l.r suffix7978 = some suffix7979 := by decide +kernel

private theorem ok_root_10_1_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_11.l.l suffix7979 = some suffix7994 := by decide +kernel

private theorem ok_root_10_1_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.l T5_11.l.r suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_10_1_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_11.l.l suffix7995 = some suffix8028 := by decide +kernel

private theorem ok_root_10_1_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.l.r T5_11.l.r suffix8028 = some suffix8029 := by decide +kernel

private theorem ok_root_10_1_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_11.l.l suffix8029 = some suffix8042 := by decide +kernel

private theorem ok_root_10_1_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.l T5_11.l.r suffix8042 = some suffix8043 := by decide +kernel

private theorem ok_root_10_1_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_11.l.l suffix8043 = some suffix8076 := by decide +kernel

private theorem ok_root_10_1_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.l.r T5_11.l.r suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_10_1_11_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_11.l.l suffix8077 = some suffix8098 := by decide +kernel

private theorem ok_root_10_1_11_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.l T5_11.l.r suffix8098 = some suffix8099 := by decide +kernel

private theorem ok_root_10_1_11_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_11.l.l suffix8099 = some suffix8132 := by decide +kernel

private theorem ok_root_10_1_11_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.l.r T5_11.l.r suffix8132 = some suffix8155 := by decide +kernel

private theorem ok_root_10_1_11_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_11.l.l suffix8155 = some suffix8156 := by decide +kernel

private theorem ok_root_10_1_11_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.l T5_11.l.r suffix8156 = some suffix8156 := by decide +kernel

private theorem ok_root_10_1_11_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_11.l.l suffix8156 = some suffix8157 := by decide +kernel

private theorem ok_root_10_1_11_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.l.r T5_11.l.r suffix8157 = some suffix8158 := by decide +kernel

private theorem ok_root_10_1_11_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_11.l.l suffix8158 = some suffix8165 := by decide +kernel

private theorem ok_root_10_1_11_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.l T5_11.l.r suffix8165 = some suffix8166 := by decide +kernel

private theorem ok_root_10_1_11_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_11.l.l suffix8166 = some suffix8193 := by decide +kernel

private theorem ok_root_10_1_11_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.l.r T5_11.l.r suffix8193 = some suffix8194 := by decide +kernel

private theorem ok_root_10_1_11_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_11.l.l suffix8194 = some suffix8204 := by decide +kernel

private theorem ok_root_10_1_11_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.l T5_11.l.r suffix8204 = some suffix8205 := by decide +kernel

private theorem ok_root_10_1_11_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_11.l.l suffix8205 = some suffix8237 := by decide +kernel

private theorem ok_root_10_1_11_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.l.r T5_11.l.r suffix8237 = some suffix8238 := by decide +kernel

private theorem ok_root_10_1_11_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_11.l.l suffix8238 = some suffix8262 := by decide +kernel

private theorem ok_root_10_1_11_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.l T5_11.l.r suffix8262 = some suffix8263 := by decide +kernel

private theorem ok_root_10_1_11_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_11.l.l suffix8263 = some suffix8296 := by decide +kernel

private theorem ok_root_10_1_11_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.l.r T5_11.l.r suffix8296 = some suffix8325 := by decide +kernel

private theorem ok_root_10_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_11.l suffix7974 = some suffix8325 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.l T5_11.l suffix7975 = some suffix8325
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_10_1_11_b16_b0
            · exact ok_root_10_1_11_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7978)
            · exact ok_root_10_1_11_b16_b2
            · exact ok_root_10_1_11_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_10_1_11_b16_b4
            · exact ok_root_10_1_11_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
            · exact ok_root_10_1_11_b16_b6
            · exact ok_root_10_1_11_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8042)
            · exact ok_root_10_1_11_b16_b8
            · exact ok_root_10_1_11_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
            · exact ok_root_10_1_11_b16_b10
            · exact ok_root_10_1_11_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
            · exact ok_root_10_1_11_b16_b12
            · exact ok_root_10_1_11_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8132)
            · exact ok_root_10_1_11_b16_b14
            · exact ok_root_10_1_11_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
            · exact ok_root_10_1_11_b16_b16
            · exact ok_root_10_1_11_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_10_1_11_b16_b18
            · exact ok_root_10_1_11_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_10_1_11_b16_b20
            · exact ok_root_10_1_11_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8193)
            · exact ok_root_10_1_11_b16_b22
            · exact ok_root_10_1_11_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
            · exact ok_root_10_1_11_b16_b24
            · exact ok_root_10_1_11_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_10_1_11_b16_b26
            · exact ok_root_10_1_11_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8262)
            · exact ok_root_10_1_11_b16_b28
            · exact ok_root_10_1_11_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8296)
            · exact ok_root_10_1_11_b16_b30
            · exact ok_root_10_1_11_b16_b31

private theorem ok_root_10_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_1.l T5_11.r suffix8325 = some suffix8330 := by decide +kernel

private theorem ok_root_10_1_11_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix8331 = some suffix8332 := by decide +kernel

private theorem ok_root_10_1_11_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix8332 = some suffix8333 := by decide +kernel

private theorem ok_root_10_1_11_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix8333 = some suffix8334 := by decide +kernel

private theorem ok_root_10_1_11_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix8334 = some suffix8335 := by decide +kernel

private theorem ok_root_10_1_11_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix8335 = some suffix8368 := by decide +kernel

private theorem ok_root_10_1_11_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_10_1_11_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix8369 = some suffix8402 := by decide +kernel

private theorem ok_root_10_1_11_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix8402 = some suffix8403 := by decide +kernel

private theorem ok_root_10_1_11_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix8403 = some suffix8436 := by decide +kernel

private theorem ok_root_10_1_11_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix8436 = some suffix8466 := by decide +kernel

private theorem ok_root_10_1_11_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix8466 = some suffix8499 := by decide +kernel

private theorem ok_root_10_1_11_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix8499 = some suffix8527 := by decide +kernel

private theorem ok_root_10_1_11_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix8527 = some suffix8560 := by decide +kernel

private theorem ok_root_10_1_11_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix8560 = some suffix8593 := by decide +kernel

private theorem ok_root_10_1_11_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix8593 = some suffix8626 := by decide +kernel

private theorem ok_root_10_1_11_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix8626 = some suffix8659 := by decide +kernel

private theorem ok_root_10_1_11_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.l suffix8659 = some suffix8660 := by decide +kernel

private theorem ok_root_10_1_11_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.l T5_11.l.r suffix8660 = some suffix8661 := by decide +kernel

private theorem ok_root_10_1_11_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.l suffix8661 = some suffix8662 := by decide +kernel

private theorem ok_root_10_1_11_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.l T4_1.r.r T5_11.l.r suffix8662 = some suffix8663 := by decide +kernel

private theorem ok_root_10_1_11_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.l suffix8663 = some suffix8696 := by decide +kernel

private theorem ok_root_10_1_11_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.l T5_11.l.r suffix8696 = some suffix8697 := by decide +kernel

private theorem ok_root_10_1_11_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.l suffix8697 = some suffix8729 := by decide +kernel

private theorem ok_root_10_1_11_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.l.r T4_1.r.r T5_11.l.r suffix8729 = some suffix8730 := by decide +kernel

private theorem ok_root_10_1_11_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.l suffix8730 = some suffix8763 := by decide +kernel

private theorem ok_root_10_1_11_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.l T5_11.l.r suffix8763 = some suffix8764 := by decide +kernel

private theorem ok_root_10_1_11_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.l suffix8764 = some suffix8797 := by decide +kernel

private theorem ok_root_10_1_11_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.l T4_1.r.r T5_11.l.r suffix8797 = some suffix8798 := by decide +kernel

private theorem ok_root_10_1_11_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.l suffix8798 = some suffix8831 := by decide +kernel

private theorem ok_root_10_1_11_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.l T5_11.l.r suffix8831 = some suffix8864 := by decide +kernel

private theorem ok_root_10_1_11_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.l suffix8864 = some suffix8897 := by decide +kernel

private theorem ok_root_10_1_11_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.l.r T4_1.r.r T5_11.l.r suffix8897 = some suffix8930 := by decide +kernel

private theorem ok_root_10_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.l suffix8330 = some suffix8930 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.l suffix8331 = some suffix8930
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8332)
            · exact ok_root_10_1_11_b18_b0
            · exact ok_root_10_1_11_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_10_1_11_b18_b2
            · exact ok_root_10_1_11_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_10_1_11_b18_b4
            · exact ok_root_10_1_11_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_10_1_11_b18_b6
            · exact ok_root_10_1_11_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
            · exact ok_root_10_1_11_b18_b8
            · exact ok_root_10_1_11_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8499)
            · exact ok_root_10_1_11_b18_b10
            · exact ok_root_10_1_11_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8560)
            · exact ok_root_10_1_11_b18_b12
            · exact ok_root_10_1_11_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8626)
            · exact ok_root_10_1_11_b18_b14
            · exact ok_root_10_1_11_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8660)
            · exact ok_root_10_1_11_b18_b16
            · exact ok_root_10_1_11_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8662)
            · exact ok_root_10_1_11_b18_b18
            · exact ok_root_10_1_11_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8696)
            · exact ok_root_10_1_11_b18_b20
            · exact ok_root_10_1_11_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
            · exact ok_root_10_1_11_b18_b22
            · exact ok_root_10_1_11_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8763)
            · exact ok_root_10_1_11_b18_b24
            · exact ok_root_10_1_11_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8797)
            · exact ok_root_10_1_11_b18_b26
            · exact ok_root_10_1_11_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8831)
            · exact ok_root_10_1_11_b18_b28
            · exact ok_root_10_1_11_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
            · exact ok_root_10_1_11_b18_b30
            · exact ok_root_10_1_11_b18_b31

private theorem ok_root_10_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_1.r T5_11.r suffix8930 = some suffix8939 := by decide +kernel

private theorem ok_root_10_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.l suffix8939 = some suffix9088 := by decide +kernel

private theorem ok_root_10_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.l T5_11.r suffix9088 = some suffix9089 := by decide +kernel

private theorem ok_root_10_1_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l suffix9090 = some suffix9121 := by decide +kernel

private theorem ok_root_10_1_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r suffix9121 = some suffix9122 := by decide +kernel

private theorem ok_root_10_1_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l suffix9122 = some suffix9152 := by decide +kernel

private theorem ok_root_10_1_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r suffix9152 = some suffix9153 := by decide +kernel

private theorem ok_root_10_1_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l suffix9153 = some suffix9154 := by decide +kernel

private theorem ok_root_10_1_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r suffix9154 = some suffix9154 := by decide +kernel

private theorem ok_root_10_1_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l suffix9154 = some suffix9155 := by decide +kernel

private theorem ok_root_10_1_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r suffix9155 = some suffix9155 := by decide +kernel

private theorem ok_root_10_1_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l suffix9155 = some suffix9188 := by decide +kernel

private theorem ok_root_10_1_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r suffix9188 = some suffix9216 := by decide +kernel

private theorem ok_root_10_1_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l suffix9216 = some suffix9249 := by decide +kernel

private theorem ok_root_10_1_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r suffix9249 = some suffix9280 := by decide +kernel

private theorem ok_root_10_1_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l suffix9280 = some suffix9281 := by decide +kernel

private theorem ok_root_10_1_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r suffix9281 = some suffix9282 := by decide +kernel

private theorem ok_root_10_1_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l suffix9282 = some suffix9283 := by decide +kernel

private theorem ok_root_10_1_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r suffix9283 = some suffix9284 := by decide +kernel

private theorem ok_root_10_1_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.l suffix9284 = some suffix9317 := by decide +kernel

private theorem ok_root_10_1_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.l T5_11.l.r suffix9317 = some suffix9318 := by decide +kernel

private theorem ok_root_10_1_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.l suffix9318 = some suffix9349 := by decide +kernel

private theorem ok_root_10_1_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.l T4_1.r.r T5_11.l.r suffix9349 = some suffix9350 := by decide +kernel

private theorem ok_root_10_1_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.l suffix9350 = some suffix9351 := by decide +kernel

private theorem ok_root_10_1_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.l T5_11.l.r suffix9351 = some suffix9352 := by decide +kernel

private theorem ok_root_10_1_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.l suffix9352 = some suffix9353 := by decide +kernel

private theorem ok_root_10_1_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.l T3_10.r.r T4_1.r.r T5_11.l.r suffix9353 = some suffix9354 := by decide +kernel

private theorem ok_root_10_1_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.l suffix9354 = some suffix9387 := by decide +kernel

private theorem ok_root_10_1_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.l T5_11.l.r suffix9387 = some suffix9420 := by decide +kernel

private theorem ok_root_10_1_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.l suffix9420 = some suffix9453 := by decide +kernel

private theorem ok_root_10_1_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.l T4_1.r.r T5_11.l.r suffix9453 = some suffix9486 := by decide +kernel

private theorem ok_root_10_1_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.l suffix9486 = some suffix9487 := by decide +kernel

private theorem ok_root_10_1_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.l T5_11.l.r suffix9487 = some suffix9488 := by decide +kernel

private theorem ok_root_10_1_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.l suffix9488 = some suffix9489 := by decide +kernel

private theorem ok_root_10_1_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.l.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.l.r T3_10.r.r T4_1.r.r T5_11.l.r suffix9489 = some suffix9490 := by decide +kernel

private theorem ok_root_10_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.l suffix9089 = some suffix9490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.l suffix9090 = some suffix9490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_10_1_11_b22_b0
            · exact ok_root_10_1_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
            · exact ok_root_10_1_11_b22_b2
            · exact ok_root_10_1_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_10_1_11_b22_b4
            · exact ok_root_10_1_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_10_1_11_b22_b6
            · exact ok_root_10_1_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
            · exact ok_root_10_1_11_b22_b8
            · exact ok_root_10_1_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_10_1_11_b22_b10
            · exact ok_root_10_1_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_10_1_11_b22_b12
            · exact ok_root_10_1_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9283)
            · exact ok_root_10_1_11_b22_b14
            · exact ok_root_10_1_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_10_1_11_b22_b16
            · exact ok_root_10_1_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
            · exact ok_root_10_1_11_b22_b18
            · exact ok_root_10_1_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_10_1_11_b22_b20
            · exact ok_root_10_1_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_10_1_11_b22_b22
            · exact ok_root_10_1_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_10_1_11_b22_b24
            · exact ok_root_10_1_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9453)
            · exact ok_root_10_1_11_b22_b26
            · exact ok_root_10_1_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9487)
            · exact ok_root_10_1_11_b22_b28
            · exact ok_root_10_1_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9489)
            · exact ok_root_10_1_11_b22_b30
            · exact ok_root_10_1_11_b22_b31

private theorem ok_root_10_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_1.r T5_11.r suffix9490 = some suffix9497 := by decide +kernel

private theorem ok_root_10_1_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l suffix9498 = some suffix9499 := by decide +kernel

private theorem ok_root_10_1_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r suffix9499 = some suffix9499 := by decide +kernel

private theorem ok_root_10_1_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l suffix9499 = some suffix9519 := by decide +kernel

private theorem ok_root_10_1_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r suffix9519 = some suffix9527 := by decide +kernel

private theorem ok_root_10_1_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l suffix9527 = some suffix9534 := by decide +kernel

private theorem ok_root_10_1_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r suffix9534 = some suffix9535 := by decide +kernel

private theorem ok_root_10_1_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l suffix9535 = some suffix9568 := by decide +kernel

private theorem ok_root_10_1_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r suffix9568 = some suffix9589 := by decide +kernel

private theorem ok_root_10_1_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l suffix9589 = some suffix9589 := by decide +kernel

private theorem ok_root_10_1_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r suffix9589 = some suffix9589 := by decide +kernel

private theorem ok_root_10_1_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l suffix9589 = some suffix9591 := by decide +kernel

private theorem ok_root_10_1_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r suffix9591 = some suffix9592 := by decide +kernel

private theorem ok_root_10_1_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l suffix9592 = some suffix9592 := by decide +kernel

private theorem ok_root_10_1_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r suffix9592 = some suffix9592 := by decide +kernel

private theorem ok_root_10_1_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l suffix9592 = some suffix9601 := by decide +kernel

private theorem ok_root_10_1_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r suffix9601 = some suffix9604 := by decide +kernel

private theorem ok_root_10_1_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.l suffix9604 = some suffix9607 := by decide +kernel

private theorem ok_root_10_1_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.l T5_11.l.r suffix9607 = some suffix9608 := by decide +kernel

private theorem ok_root_10_1_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.l suffix9608 = some suffix9636 := by decide +kernel

private theorem ok_root_10_1_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.l.r T5_11.l.r suffix9636 = some suffix9650 := by decide +kernel

private theorem ok_root_10_1_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.l suffix9650 = some suffix9661 := by decide +kernel

private theorem ok_root_10_1_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.l T5_11.l.r suffix9661 = some suffix9662 := by decide +kernel

private theorem ok_root_10_1_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.l suffix9662 = some suffix9695 := by decide +kernel

private theorem ok_root_10_1_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.l.r T5_11.l.r suffix9695 = some suffix9725 := by decide +kernel

private theorem ok_root_10_1_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.l suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_10_1_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.l T5_11.l.r suffix9725 = some suffix9725 := by decide +kernel

private theorem ok_root_10_1_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.l suffix9725 = some suffix9726 := by decide +kernel

private theorem ok_root_10_1_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.l.r T5_11.l.r suffix9726 = some suffix9727 := by decide +kernel

private theorem ok_root_10_1_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.l suffix9727 = some suffix9728 := by decide +kernel

private theorem ok_root_10_1_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.l T5_11.l.r suffix9728 = some suffix9728 := by decide +kernel

private theorem ok_root_10_1_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.l suffix9728 = some suffix9744 := by decide +kernel

private theorem ok_root_10_1_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.l.r T5_11.l.r suffix9744 = some suffix9755 := by decide +kernel

private theorem ok_root_10_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.l suffix9497 = some suffix9755 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.l suffix9498 = some suffix9755
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
            · exact ok_root_10_1_11_b24_b0
            · exact ok_root_10_1_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_10_1_11_b24_b2
            · exact ok_root_10_1_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
            · exact ok_root_10_1_11_b24_b4
            · exact ok_root_10_1_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
            · exact ok_root_10_1_11_b24_b6
            · exact ok_root_10_1_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
            · exact ok_root_10_1_11_b24_b8
            · exact ok_root_10_1_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
            · exact ok_root_10_1_11_b24_b10
            · exact ok_root_10_1_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
            · exact ok_root_10_1_11_b24_b12
            · exact ok_root_10_1_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9601)
            · exact ok_root_10_1_11_b24_b14
            · exact ok_root_10_1_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
            · exact ok_root_10_1_11_b24_b16
            · exact ok_root_10_1_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
            · exact ok_root_10_1_11_b24_b18
            · exact ok_root_10_1_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9661)
            · exact ok_root_10_1_11_b24_b20
            · exact ok_root_10_1_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9695)
            · exact ok_root_10_1_11_b24_b22
            · exact ok_root_10_1_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
            · exact ok_root_10_1_11_b24_b24
            · exact ok_root_10_1_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
            · exact ok_root_10_1_11_b24_b26
            · exact ok_root_10_1_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9728)
            · exact ok_root_10_1_11_b24_b28
            · exact ok_root_10_1_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
            · exact ok_root_10_1_11_b24_b30
            · exact ok_root_10_1_11_b24_b31

private theorem ok_root_10_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.l T5_11.r suffix9755 = some suffix9768 := by decide +kernel

private theorem ok_root_10_1_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix9769 = some suffix9802 := by decide +kernel

private theorem ok_root_10_1_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix9802 = some suffix9832 := by decide +kernel

private theorem ok_root_10_1_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix9832 = some suffix9865 := by decide +kernel

private theorem ok_root_10_1_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix9865 = some suffix9898 := by decide +kernel

private theorem ok_root_10_1_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix9898 = some suffix9931 := by decide +kernel

private theorem ok_root_10_1_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix9931 = some suffix9964 := by decide +kernel

private theorem ok_root_10_1_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix9964 = some suffix9997 := by decide +kernel

private theorem ok_root_10_1_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix9997 = some suffix10030 := by decide +kernel

private theorem ok_root_10_1_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix10030 = some suffix10047 := by decide +kernel

private theorem ok_root_10_1_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix10047 = some suffix10055 := by decide +kernel

private theorem ok_root_10_1_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix10055 = some suffix10081 := by decide +kernel

private theorem ok_root_10_1_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix10081 = some suffix10108 := by decide +kernel

private theorem ok_root_10_1_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix10108 = some suffix10137 := by decide +kernel

private theorem ok_root_10_1_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix10137 = some suffix10163 := by decide +kernel

private theorem ok_root_10_1_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix10163 = some suffix10196 := by decide +kernel

private theorem ok_root_10_1_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix10196 = some suffix10229 := by decide +kernel

private theorem ok_root_10_1_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix10229 = some suffix10262 := by decide +kernel

private theorem ok_root_10_1_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix10262 = some suffix10295 := by decide +kernel

private theorem ok_root_10_1_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix10295 = some suffix10328 := by decide +kernel

private theorem ok_root_10_1_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix10328 = some suffix10361 := by decide +kernel

private theorem ok_root_10_1_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix10361 = some suffix10394 := by decide +kernel

private theorem ok_root_10_1_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix10394 = some suffix10427 := by decide +kernel

private theorem ok_root_10_1_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix10427 = some suffix10460 := by decide +kernel

private theorem ok_root_10_1_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix10460 = some suffix10493 := by decide +kernel

private theorem ok_root_10_1_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix10493 = some suffix10494 := by decide +kernel

private theorem ok_root_10_1_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix10494 = some suffix10513 := by decide +kernel

private theorem ok_root_10_1_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix10513 = some suffix10514 := by decide +kernel

private theorem ok_root_10_1_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix10514 = some suffix10542 := by decide +kernel

private theorem ok_root_10_1_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix10542 = some suffix10575 := by decide +kernel

private theorem ok_root_10_1_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix10575 = some suffix10608 := by decide +kernel

private theorem ok_root_10_1_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix10608 = some suffix10641 := by decide +kernel

private theorem ok_root_10_1_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix10641 = some suffix10674 := by decide +kernel

private theorem ok_root_10_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.l suffix9768 = some suffix10674 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.l suffix9769 = some suffix10674
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10030)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
            · exact ok_root_10_1_11_b26_b0
            · exact ok_root_10_1_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_10_1_11_b26_b2
            · exact ok_root_10_1_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_10_1_11_b26_b4
            · exact ok_root_10_1_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9997)
            · exact ok_root_10_1_11_b26_b6
            · exact ok_root_10_1_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_10_1_11_b26_b8
            · exact ok_root_10_1_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
            · exact ok_root_10_1_11_b26_b10
            · exact ok_root_10_1_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
            · exact ok_root_10_1_11_b26_b12
            · exact ok_root_10_1_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
            · exact ok_root_10_1_11_b26_b14
            · exact ok_root_10_1_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10493)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
            · exact ok_root_10_1_11_b26_b16
            · exact ok_root_10_1_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10328)
            · exact ok_root_10_1_11_b26_b18
            · exact ok_root_10_1_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10394)
            · exact ok_root_10_1_11_b26_b20
            · exact ok_root_10_1_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10460)
            · exact ok_root_10_1_11_b26_b22
            · exact ok_root_10_1_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
            · exact ok_root_10_1_11_b26_b24
            · exact ok_root_10_1_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
            · exact ok_root_10_1_11_b26_b26
            · exact ok_root_10_1_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10575)
            · exact ok_root_10_1_11_b26_b28
            · exact ok_root_10_1_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_10_1_11_b26_b30
            · exact ok_root_10_1_11_b26_b31

private theorem ok_root_10_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_1.r T5_11.r suffix10674 = some suffix10907 := by decide +kernel

private theorem ok_root_10_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.l suffix10907 = some suffix11046 := by decide +kernel

private theorem ok_root_10_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.l T5_11.r suffix11046 = some suffix11049 := by decide +kernel

private theorem ok_root_10_1_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix11050 = some suffix11083 := by decide +kernel

private theorem ok_root_10_1_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix11083 = some suffix11113 := by decide +kernel

private theorem ok_root_10_1_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix11113 = some suffix11146 := by decide +kernel

private theorem ok_root_10_1_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix11146 = some suffix11179 := by decide +kernel

private theorem ok_root_10_1_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix11179 = some suffix11180 := by decide +kernel

private theorem ok_root_10_1_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix11180 = some suffix11181 := by decide +kernel

private theorem ok_root_10_1_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix11181 = some suffix11182 := by decide +kernel

private theorem ok_root_10_1_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix11182 = some suffix11183 := by decide +kernel

private theorem ok_root_10_1_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix11183 = some suffix11209 := by decide +kernel

private theorem ok_root_10_1_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix11209 = some suffix11226 := by decide +kernel

private theorem ok_root_10_1_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix11226 = some suffix11259 := by decide +kernel

private theorem ok_root_10_1_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix11259 = some suffix11289 := by decide +kernel

private theorem ok_root_10_1_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix11289 = some suffix11290 := by decide +kernel

private theorem ok_root_10_1_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix11290 = some suffix11291 := by decide +kernel

private theorem ok_root_10_1_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix11291 = some suffix11292 := by decide +kernel

private theorem ok_root_10_1_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix11292 = some suffix11293 := by decide +kernel

private theorem ok_root_10_1_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix11293 = some suffix11326 := by decide +kernel

private theorem ok_root_10_1_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix11326 = some suffix11359 := by decide +kernel

private theorem ok_root_10_1_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix11359 = some suffix11392 := by decide +kernel

private theorem ok_root_10_1_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix11392 = some suffix11425 := by decide +kernel

private theorem ok_root_10_1_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix11425 = some suffix11426 := by decide +kernel

private theorem ok_root_10_1_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix11426 = some suffix11427 := by decide +kernel

private theorem ok_root_10_1_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix11427 = some suffix11428 := by decide +kernel

private theorem ok_root_10_1_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix11428 = some suffix11429 := by decide +kernel

private theorem ok_root_10_1_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix11429 = some suffix11462 := by decide +kernel

private theorem ok_root_10_1_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix11462 = some suffix11494 := by decide +kernel

private theorem ok_root_10_1_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix11494 = some suffix11527 := by decide +kernel

private theorem ok_root_10_1_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix11527 = some suffix11560 := by decide +kernel

private theorem ok_root_10_1_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix11560 = some suffix11561 := by decide +kernel

private theorem ok_root_10_1_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix11561 = some suffix11562 := by decide +kernel

private theorem ok_root_10_1_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix11562 = some suffix11563 := by decide +kernel

private theorem ok_root_10_1_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix11563 = some suffix11564 := by decide +kernel

private theorem ok_root_10_1_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.l suffix11049 = some suffix11564 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.l suffix11050 = some suffix11564
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11183)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_10_1_11_b30_b0
            · exact ok_root_10_1_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11146)
            · exact ok_root_10_1_11_b30_b2
            · exact ok_root_10_1_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11180)
            · exact ok_root_10_1_11_b30_b4
            · exact ok_root_10_1_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11182)
            · exact ok_root_10_1_11_b30_b6
            · exact ok_root_10_1_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
            · exact ok_root_10_1_11_b30_b8
            · exact ok_root_10_1_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11259)
            · exact ok_root_10_1_11_b30_b10
            · exact ok_root_10_1_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
            · exact ok_root_10_1_11_b30_b12
            · exact ok_root_10_1_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
            · exact ok_root_10_1_11_b30_b14
            · exact ok_root_10_1_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
            · exact ok_root_10_1_11_b30_b16
            · exact ok_root_10_1_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
            · exact ok_root_10_1_11_b30_b18
            · exact ok_root_10_1_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11426)
            · exact ok_root_10_1_11_b30_b20
            · exact ok_root_10_1_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
            · exact ok_root_10_1_11_b30_b22
            · exact ok_root_10_1_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_10_1_11_b30_b24
            · exact ok_root_10_1_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
            · exact ok_root_10_1_11_b30_b26
            · exact ok_root_10_1_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11561)
            · exact ok_root_10_1_11_b30_b28
            · exact ok_root_10_1_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11563)
            · exact ok_root_10_1_11_b30_b30
            · exact ok_root_10_1_11_b30_b31

private theorem ok_root_10_1_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_1.r T5_11.r suffix11564 = some suffix11696 := by decide +kernel

private theorem ok_root_10_1_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add T5_11.v) T1_4 T2_3 T3_10 T4_1 T5_11 suffix7003 = some suffix11696 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_1 T5_11 suffix7004 = some suffix11696
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7974)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_10_1_11_b0
            · exact ok_root_10_1_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7393)
            · exact ok_root_10_1_11_b2
            · exact ok_root_10_1_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
            · exact ok_root_10_1_11_b4
            · exact ok_root_10_1_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7523)
            · exact ok_root_10_1_11_b6
            · exact ok_root_10_1_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_10_1_11_b8
            · exact ok_root_10_1_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
            · exact ok_root_10_1_11_b10
            · exact ok_root_10_1_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_10_1_11_b12
            · exact ok_root_10_1_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7971)
            · exact ok_root_10_1_11_b14
            · exact ok_root_10_1_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8325)
            · exact ok_root_10_1_11_b16
            · exact ok_root_10_1_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_10_1_11_b18
            · exact ok_root_10_1_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
            · exact ok_root_10_1_11_b20
            · exact ok_root_10_1_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9490)
            · exact ok_root_10_1_11_b22
            · exact ok_root_10_1_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9755)
            · exact ok_root_10_1_11_b24
            · exact ok_root_10_1_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10674)
            · exact ok_root_10_1_11_b26
            · exact ok_root_10_1_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
            · exact ok_root_10_1_11_b28
            · exact ok_root_10_1_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
            · exact ok_root_10_1_11_b30
            · exact ok_root_10_1_11_b31

private theorem ok_root_10_1 : run_root_10 T4_1 suffix861 = some suffix11696 := by
  have h12 : allH [] run_root_10_1 suffix11696 = some suffix11696 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

private noncomputable def run_root_10_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_2.v).add v.v) T1_4 T2_3 T3_10 T4_2 v

private theorem ok_root_10_2_0 : run_root_10_2 T5_0 suffix11696 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_1 : run_root_10_2 T5_1 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_2 : run_root_10_2 T5_2 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_3 : run_root_10_2 T5_3 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_4 : run_root_10_2 T5_4 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix11699 = some suffix11699 := by decide +kernel

private theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix11699 = some suffix11700 := by decide +kernel

private theorem ok_root_10_2_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.l suffix11701 = some suffix11708 := by decide +kernel

private theorem ok_root_10_2_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_10.r suffix11708 = some suffix11887 := by decide +kernel

private theorem ok_root_10_2_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.l suffix11887 = some suffix11887 := by decide +kernel

private theorem ok_root_10_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_10.r suffix11887 = some suffix11888 := by decide +kernel

private theorem ok_root_10_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.l suffix11888 = some suffix11892 := by decide +kernel

private theorem ok_root_10_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_10.r suffix11892 = some suffix11989 := by decide +kernel

private theorem ok_root_10_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.l suffix11989 = some suffix11989 := by decide +kernel

private theorem ok_root_10_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_10.r suffix11989 = some suffix11990 := by decide +kernel

private theorem ok_root_10_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.l suffix11990 = some suffix11991 := by decide +kernel

private theorem ok_root_10_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_10.r suffix11991 = some suffix12072 := by decide +kernel

private theorem ok_root_10_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.l suffix12072 = some suffix12072 := by decide +kernel

private theorem ok_root_10_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_10.r suffix12072 = some suffix12073 := by decide +kernel

private theorem ok_root_10_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.l suffix12073 = some suffix12074 := by decide +kernel

private theorem ok_root_10_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_10.r suffix12074 = some suffix12116 := by decide +kernel

private theorem ok_root_10_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.l suffix12116 = some suffix12116 := by decide +kernel

private theorem ok_root_10_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_10.r suffix12116 = some suffix12117 := by decide +kernel

private theorem ok_root_10_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.l suffix12117 = some suffix12120 := by decide +kernel

private theorem ok_root_10_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_10.r suffix12120 = some suffix12325 := by decide +kernel

private theorem ok_root_10_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.l suffix12325 = some suffix12325 := by decide +kernel

private theorem ok_root_10_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_10.r suffix12325 = some suffix12326 := by decide +kernel

private theorem ok_root_10_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.l suffix12326 = some suffix12329 := by decide +kernel

private theorem ok_root_10_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_10.r suffix12329 = some suffix12470 := by decide +kernel

private theorem ok_root_10_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.l suffix12470 = some suffix12470 := by decide +kernel

private theorem ok_root_10_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_10.r suffix12470 = some suffix12471 := by decide +kernel

private theorem ok_root_10_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.l suffix12471 = some suffix12471 := by decide +kernel

private theorem ok_root_10_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_10.r suffix12471 = some suffix12560 := by decide +kernel

private theorem ok_root_10_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.l suffix12560 = some suffix12560 := by decide +kernel

private theorem ok_root_10_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_10.r suffix12560 = some suffix12561 := by decide +kernel

private theorem ok_root_10_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.l suffix12561 = some suffix12562 := by decide +kernel

private theorem ok_root_10_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_10.r suffix12562 = some suffix12660 := by decide +kernel

private theorem ok_root_10_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.l suffix12660 = some suffix12660 := by decide +kernel

private theorem ok_root_10_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_10.r suffix12660 = some suffix12662 := by decide +kernel

private theorem ok_root_10_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_2.v).add T5_10.v) T1_4 T2_3 T3_10 T4_2 T5_10 suffix11700 = some suffix12662 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_2 T5_10 suffix11701 = some suffix12662
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12117)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11708)
            · exact ok_root_10_2_10_b0
            · exact ok_root_10_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_10_2_10_b2
            · exact ok_root_10_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11892)
            · exact ok_root_10_2_10_b4
            · exact ok_root_10_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
            · exact ok_root_10_2_10_b6
            · exact ok_root_10_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11991)
            · exact ok_root_10_2_10_b8
            · exact ok_root_10_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12072)
            · exact ok_root_10_2_10_b10
            · exact ok_root_10_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12074)
            · exact ok_root_10_2_10_b12
            · exact ok_root_10_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12116)
            · exact ok_root_10_2_10_b14
            · exact ok_root_10_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12120)
            · exact ok_root_10_2_10_b16
            · exact ok_root_10_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12325)
            · exact ok_root_10_2_10_b18
            · exact ok_root_10_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12329)
            · exact ok_root_10_2_10_b20
            · exact ok_root_10_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
            · exact ok_root_10_2_10_b22
            · exact ok_root_10_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
            · exact ok_root_10_2_10_b24
            · exact ok_root_10_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
            · exact ok_root_10_2_10_b26
            · exact ok_root_10_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12562)
            · exact ok_root_10_2_10_b28
            · exact ok_root_10_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_10_2_10_b30
            · exact ok_root_10_2_10_b31

private theorem ok_root_10_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.l suffix12663 = some suffix12731 := by decide +kernel

private theorem ok_root_10_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.l T5_11.r suffix12731 = some suffix12732 := by decide +kernel

private theorem ok_root_10_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.l suffix12732 = some suffix12733 := by decide +kernel

private theorem ok_root_10_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.l T4_2.r T5_11.r suffix12733 = some suffix12733 := by decide +kernel

private theorem ok_root_10_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.l suffix12733 = some suffix12767 := by decide +kernel

private theorem ok_root_10_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.l T5_11.r suffix12767 = some suffix12767 := by decide +kernel

private theorem ok_root_10_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.l suffix12767 = some suffix12768 := by decide +kernel

private theorem ok_root_10_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_10.r T4_2.r T5_11.r suffix12768 = some suffix12768 := by decide +kernel

private theorem ok_root_10_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.l suffix12768 = some suffix12895 := by decide +kernel

private theorem ok_root_10_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_2.l T5_11.r suffix12895 = some suffix12901 := by decide +kernel

private theorem ok_root_10_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_11.l suffix12901 = some suffix12902 := by decide +kernel

private theorem ok_root_10_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.l T4_2.r T5_11.r suffix12902 = some suffix12903 := by decide +kernel

private theorem ok_root_10_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_11.l suffix12903 = some suffix12999 := by decide +kernel

private theorem ok_root_10_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.r T4_2.l T5_11.r suffix12999 = some suffix13003 := by decide +kernel

private theorem ok_root_10_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_11.l suffix13003 = some suffix13004 := by decide +kernel

private theorem ok_root_10_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_10.r T4_2.r T5_11.r suffix13004 = some suffix13005 := by decide +kernel

private theorem ok_root_10_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_11.l suffix13005 = some suffix13218 := by decide +kernel

private theorem ok_root_10_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_2.l T5_11.r suffix13218 = some suffix13221 := by decide +kernel

private theorem ok_root_10_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_11.l suffix13221 = some suffix13222 := by decide +kernel

private theorem ok_root_10_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.l T4_2.r T5_11.r suffix13222 = some suffix13222 := by decide +kernel

private theorem ok_root_10_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_11.l suffix13222 = some suffix13406 := by decide +kernel

private theorem ok_root_10_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_2.l T5_11.r suffix13406 = some suffix13410 := by decide +kernel

private theorem ok_root_10_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_11.l suffix13410 = some suffix13411 := by decide +kernel

private theorem ok_root_10_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_10.r T4_2.r T5_11.r suffix13411 = some suffix13411 := by decide +kernel

private theorem ok_root_10_2_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_2.l.l T5_11.l.l suffix13412 = some suffix13445 := by decide +kernel

private theorem ok_root_10_2_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_2.l.l T5_11.l.r suffix13445 = some suffix13471 := by decide +kernel

private theorem ok_root_10_2_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_2.l.r T5_11.l.l suffix13471 = some suffix13472 := by decide +kernel

private theorem ok_root_10_2_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.l T4_2.l.r T5_11.l.r suffix13472 = some suffix13473 := by decide +kernel

private theorem ok_root_10_2_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_2.l.l T5_11.l.l suffix13473 = some suffix13506 := by decide +kernel

private theorem ok_root_10_2_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_2.l.l T5_11.l.r suffix13506 = some suffix13539 := by decide +kernel

private theorem ok_root_10_2_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_2.l.r T5_11.l.l suffix13539 = some suffix13563 := by decide +kernel

private theorem ok_root_10_2_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.l.r T4_2.l.r T5_11.l.r suffix13563 = some suffix13579 := by decide +kernel

private theorem ok_root_10_2_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_2.l.l T5_11.l.l suffix13579 = some suffix13580 := by decide +kernel

private theorem ok_root_10_2_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_2.l.l T5_11.l.r suffix13580 = some suffix13601 := by decide +kernel

private theorem ok_root_10_2_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_2.l.r T5_11.l.l suffix13601 = some suffix13602 := by decide +kernel

private theorem ok_root_10_2_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.l T4_2.l.r T5_11.l.r suffix13602 = some suffix13603 := by decide +kernel

private theorem ok_root_10_2_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_2.l.l T5_11.l.l suffix13603 = some suffix13636 := by decide +kernel

private theorem ok_root_10_2_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_2.l.l T5_11.l.r suffix13636 = some suffix13669 := by decide +kernel

private theorem ok_root_10_2_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_2.l.r T5_11.l.l suffix13669 = some suffix13686 := by decide +kernel

private theorem ok_root_10_2_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.l.r T4_2.l.r T5_11.l.r suffix13686 = some suffix13707 := by decide +kernel

private theorem ok_root_10_2_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_2.l.l T5_11.l.l suffix13707 = some suffix13733 := by decide +kernel

private theorem ok_root_10_2_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_2.l.l T5_11.l.r suffix13733 = some suffix13757 := by decide +kernel

private theorem ok_root_10_2_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_2.l.r T5_11.l.l suffix13757 = some suffix13758 := by decide +kernel

private theorem ok_root_10_2_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.l T4_2.l.r T5_11.l.r suffix13758 = some suffix13759 := by decide +kernel

private theorem ok_root_10_2_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_2.l.l T5_11.l.l suffix13759 = some suffix13792 := by decide +kernel

private theorem ok_root_10_2_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_2.l.l T5_11.l.r suffix13792 = some suffix13825 := by decide +kernel

private theorem ok_root_10_2_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_2.l.r T5_11.l.l suffix13825 = some suffix13846 := by decide +kernel

private theorem ok_root_10_2_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.l.r T4_2.l.r T5_11.l.r suffix13846 = some suffix13861 := by decide +kernel

private theorem ok_root_10_2_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_2.l.l T5_11.l.l suffix13861 = some suffix13862 := by decide +kernel

private theorem ok_root_10_2_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_2.l.l T5_11.l.r suffix13862 = some suffix13883 := by decide +kernel

private theorem ok_root_10_2_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_2.l.r T5_11.l.l suffix13883 = some suffix13884 := by decide +kernel

private theorem ok_root_10_2_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.l T4_2.l.r T5_11.l.r suffix13884 = some suffix13885 := by decide +kernel

private theorem ok_root_10_2_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_2.l.l T5_11.l.l suffix13885 = some suffix13916 := by decide +kernel

private theorem ok_root_10_2_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_2.l.l T5_11.l.r suffix13916 = some suffix13949 := by decide +kernel

private theorem ok_root_10_2_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_2.l.r T5_11.l.l suffix13949 = some suffix13963 := by decide +kernel

private theorem ok_root_10_2_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.l.r T4_2.l.r T5_11.l.r suffix13963 = some suffix13988 := by decide +kernel

private theorem ok_root_10_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_11.l suffix13411 = some suffix13988 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.l T4_2.l T5_11.l suffix13412 = some suffix13988
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13445)
            · exact ok_root_10_2_11_b24_b0
            · exact ok_root_10_2_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13472)
            · exact ok_root_10_2_11_b24_b2
            · exact ok_root_10_2_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13506)
            · exact ok_root_10_2_11_b24_b4
            · exact ok_root_10_2_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13563)
            · exact ok_root_10_2_11_b24_b6
            · exact ok_root_10_2_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13580)
            · exact ok_root_10_2_11_b24_b8
            · exact ok_root_10_2_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13602)
            · exact ok_root_10_2_11_b24_b10
            · exact ok_root_10_2_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13636)
            · exact ok_root_10_2_11_b24_b12
            · exact ok_root_10_2_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13686)
            · exact ok_root_10_2_11_b24_b14
            · exact ok_root_10_2_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13861)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13733)
            · exact ok_root_10_2_11_b24_b16
            · exact ok_root_10_2_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13758)
            · exact ok_root_10_2_11_b24_b18
            · exact ok_root_10_2_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13792)
            · exact ok_root_10_2_11_b24_b20
            · exact ok_root_10_2_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13846)
            · exact ok_root_10_2_11_b24_b22
            · exact ok_root_10_2_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13862)
            · exact ok_root_10_2_11_b24_b24
            · exact ok_root_10_2_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
            · exact ok_root_10_2_11_b24_b26
            · exact ok_root_10_2_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13916)
            · exact ok_root_10_2_11_b24_b28
            · exact ok_root_10_2_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13963)
            · exact ok_root_10_2_11_b24_b30
            · exact ok_root_10_2_11_b24_b31

private theorem ok_root_10_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_2.l T5_11.r suffix13988 = some suffix14107 := by decide +kernel

private theorem ok_root_10_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_11.l suffix14107 = some suffix14112 := by decide +kernel

private theorem ok_root_10_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.l.v).add T4_2.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.l T4_2.r T5_11.r suffix14112 = some suffix14114 := by decide +kernel

private theorem ok_root_10_2_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_2.l.l T5_11.l.l suffix14115 = some suffix14148 := by decide +kernel

private theorem ok_root_10_2_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_2.l.l T5_11.l.r suffix14148 = some suffix14181 := by decide +kernel

private theorem ok_root_10_2_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_2.l.r T5_11.l.l suffix14181 = some suffix14214 := by decide +kernel

private theorem ok_root_10_2_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.l T4_2.l.r T5_11.l.r suffix14214 = some suffix14236 := by decide +kernel

private theorem ok_root_10_2_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_2.l.l T5_11.l.l suffix14236 = some suffix14237 := by decide +kernel

private theorem ok_root_10_2_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_2.l.l T5_11.l.r suffix14237 = some suffix14238 := by decide +kernel

private theorem ok_root_10_2_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_2.l.r T5_11.l.l suffix14238 = some suffix14239 := by decide +kernel

private theorem ok_root_10_2_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_10.r.r T4_2.l.r T5_11.l.r suffix14239 = some suffix14240 := by decide +kernel

private theorem ok_root_10_2_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_2.l.l T5_11.l.l suffix14240 = some suffix14272 := by decide +kernel

private theorem ok_root_10_2_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_2.l.l T5_11.l.r suffix14272 = some suffix14305 := by decide +kernel

private theorem ok_root_10_2_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_2.l.r T5_11.l.l suffix14305 = some suffix14328 := by decide +kernel

private theorem ok_root_10_2_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.l T4_2.l.r T5_11.l.r suffix14328 = some suffix14357 := by decide +kernel

private theorem ok_root_10_2_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_2.l.l T5_11.l.l suffix14357 = some suffix14358 := by decide +kernel

private theorem ok_root_10_2_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_2.l.l T5_11.l.r suffix14358 = some suffix14359 := by decide +kernel

private theorem ok_root_10_2_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_2.l.r T5_11.l.l suffix14359 = some suffix14360 := by decide +kernel

private theorem ok_root_10_2_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_10.r.r T4_2.l.r T5_11.l.r suffix14360 = some suffix14361 := by decide +kernel

private theorem ok_root_10_2_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_2.l.l T5_11.l.l suffix14361 = some suffix14394 := by decide +kernel

private theorem ok_root_10_2_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_2.l.l T5_11.l.r suffix14394 = some suffix14427 := by decide +kernel

private theorem ok_root_10_2_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_2.l.r T5_11.l.l suffix14427 = some suffix14457 := by decide +kernel

private theorem ok_root_10_2_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.l T4_2.l.r T5_11.l.r suffix14457 = some suffix14484 := by decide +kernel

private theorem ok_root_10_2_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_2.l.l T5_11.l.l suffix14484 = some suffix14485 := by decide +kernel

private theorem ok_root_10_2_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_2.l.l T5_11.l.r suffix14485 = some suffix14486 := by decide +kernel

private theorem ok_root_10_2_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_2.l.r T5_11.l.l suffix14486 = some suffix14487 := by decide +kernel

private theorem ok_root_10_2_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_10.r.r T4_2.l.r T5_11.l.r suffix14487 = some suffix14488 := by decide +kernel

private theorem ok_root_10_2_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_2.l.l T5_11.l.l suffix14488 = some suffix14521 := by decide +kernel

private theorem ok_root_10_2_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_2.l.l T5_11.l.r suffix14521 = some suffix14554 := by decide +kernel

private theorem ok_root_10_2_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_2.l.r T5_11.l.l suffix14554 = some suffix14581 := by decide +kernel

private theorem ok_root_10_2_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.l T4_2.l.r T5_11.l.r suffix14581 = some suffix14614 := by decide +kernel

private theorem ok_root_10_2_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_2.l.l T5_11.l.l suffix14614 = some suffix14615 := by decide +kernel

private theorem ok_root_10_2_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_2.l.l T5_11.l.r suffix14615 = some suffix14616 := by decide +kernel

private theorem ok_root_10_2_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_2.l.r T5_11.l.l suffix14616 = some suffix14617 := by decide +kernel

private theorem ok_root_10_2_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_10.r.r T4_2.l.r T5_11.l.r suffix14617 = some suffix14618 := by decide +kernel

private theorem ok_root_10_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_11.l suffix14114 = some suffix14618 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_3.r T3_10.r T4_2.l T5_11.l suffix14115 = some suffix14618
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14361)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14240)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14148)
            · exact ok_root_10_2_11_b28_b0
            · exact ok_root_10_2_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14214)
            · exact ok_root_10_2_11_b28_b2
            · exact ok_root_10_2_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14237)
            · exact ok_root_10_2_11_b28_b4
            · exact ok_root_10_2_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14239)
            · exact ok_root_10_2_11_b28_b6
            · exact ok_root_10_2_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14272)
            · exact ok_root_10_2_11_b28_b8
            · exact ok_root_10_2_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14328)
            · exact ok_root_10_2_11_b28_b10
            · exact ok_root_10_2_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14358)
            · exact ok_root_10_2_11_b28_b12
            · exact ok_root_10_2_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14360)
            · exact ok_root_10_2_11_b28_b14
            · exact ok_root_10_2_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14394)
            · exact ok_root_10_2_11_b28_b16
            · exact ok_root_10_2_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14457)
            · exact ok_root_10_2_11_b28_b18
            · exact ok_root_10_2_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14485)
            · exact ok_root_10_2_11_b28_b20
            · exact ok_root_10_2_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14487)
            · exact ok_root_10_2_11_b28_b22
            · exact ok_root_10_2_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14521)
            · exact ok_root_10_2_11_b28_b24
            · exact ok_root_10_2_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14581)
            · exact ok_root_10_2_11_b28_b26
            · exact ok_root_10_2_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14615)
            · exact ok_root_10_2_11_b28_b28
            · exact ok_root_10_2_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14617)
            · exact ok_root_10_2_11_b28_b30
            · exact ok_root_10_2_11_b28_b31

private theorem ok_root_10_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.l.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_2.l T5_11.r suffix14618 = some suffix14751 := by decide +kernel

private theorem ok_root_10_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.l.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_11.l suffix14751 = some suffix14768 := by decide +kernel

private theorem ok_root_10_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_10.r.v).add T4_2.r.v).add T5_11.r.v) T1_4.r T2_3.r T3_10.r T4_2.r T5_11.r suffix14768 = some suffix14772 := by decide +kernel

private theorem ok_root_10_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_2.v).add T5_11.v) T1_4 T2_3 T3_10 T4_2 T5_11 suffix12662 = some suffix14772 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_3 T3_10 T4_2 T5_11 suffix12663 = some suffix14772
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13005)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12768)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12731)
            · exact ok_root_10_2_11_b0
            · exact ok_root_10_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12733)
            · exact ok_root_10_2_11_b2
            · exact ok_root_10_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12767)
            · exact ok_root_10_2_11_b4
            · exact ok_root_10_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12768)
            · exact ok_root_10_2_11_b6
            · exact ok_root_10_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12895)
            · exact ok_root_10_2_11_b8
            · exact ok_root_10_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12902)
            · exact ok_root_10_2_11_b10
            · exact ok_root_10_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12999)
            · exact ok_root_10_2_11_b12
            · exact ok_root_10_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13004)
            · exact ok_root_10_2_11_b14
            · exact ok_root_10_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
            · exact ok_root_10_2_11_b16
            · exact ok_root_10_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13222)
            · exact ok_root_10_2_11_b18
            · exact ok_root_10_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13406)
            · exact ok_root_10_2_11_b20
            · exact ok_root_10_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13411)
            · exact ok_root_10_2_11_b22
            · exact ok_root_10_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13988)
            · exact ok_root_10_2_11_b24
            · exact ok_root_10_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14112)
            · exact ok_root_10_2_11_b26
            · exact ok_root_10_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14618)
            · exact ok_root_10_2_11_b28
            · exact ok_root_10_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14768)
            · exact ok_root_10_2_11_b30
            · exact ok_root_10_2_11_b31

private theorem ok_root_10_2 : run_root_10 T4_2 suffix11696 = some suffix14772 := by
  have h12 : allH [] run_root_10_2 suffix14772 = some suffix14772 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

private theorem ok_root_10_3 : run_root_10 T4_3 suffix14772 = some suffix14774 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix14774 = some suffix14774 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix14774 = some suffix14778 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14778 = some suffix14784 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix798 = some suffix14784 := by
  have h12 : allH [] run_root_10 suffix14784 = some suffix14784 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix14784 = some suffix14833 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_3.v) T1_4 T2_3 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_3 L3 L4 L5 hs_4_3 = true := by
  rw [Replay04_03.original]
  exact Replay04_03.checked
#print axioms sub2_4_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
