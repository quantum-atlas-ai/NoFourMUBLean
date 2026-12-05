import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_7.v).add v.v) T1_0 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_7.v).add v.v) T1_0 T2_7 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix135 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix135 = some suffix143 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix143 = some suffix147 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix147 = some suffix149 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix149 = some suffix150 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix150 = some suffix152 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix152 = some suffix285 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix285 = some suffix485 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix485 = some suffix488 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix132 = some suffix488 := by
  have h12 : allH [] run_root_7 suffix488 = some suffix488 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix488 = some suffix534 := by decide +kernel

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_9.v).add v.v) T1_0 T2_7 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix534 = some suffix534 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix534 = some suffix536 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix536 = some suffix538 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix538 = some suffix540 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix540 = some suffix542 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix542 = some suffix543 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix543 = some suffix543 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix543 = some suffix544 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix544 = some suffix554 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix554 = some suffix787 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix787 = some suffix824 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix824 = some suffix825 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix534 = some suffix825 := by
  have h12 : allH [] run_root_9 suffix825 = some suffix825 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add v.v) T1_0 T2_7 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix825 = some suffix825 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix825 = some suffix829 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix829 = some suffix835 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix835 = some suffix891 := by decide +kernel

private noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_9.v).add v.v) T1_0 T2_7 T3_10 T4_9 v

private theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix891 = some suffix891 := by decide +kernel

private theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix891 = some suffix893 := by decide +kernel

private theorem ok_root_10_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.l suffix894 = some suffix995 := by decide +kernel

private theorem ok_root_10_9_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_10_9_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix997 = some suffix998 := by decide +kernel

private theorem ok_root_10_9_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix998 = some suffix1031 := by decide +kernel

private theorem ok_root_10_9_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix1031 = some suffix1060 := by decide +kernel

private theorem ok_root_10_9_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix1060 = some suffix1072 := by decide +kernel

private theorem ok_root_10_9_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix1072 = some suffix1075 := by decide +kernel

private theorem ok_root_10_9_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix1075 = some suffix1106 := by decide +kernel

private theorem ok_root_10_9_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix1106 = some suffix1127 := by decide +kernel

private theorem ok_root_10_9_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix1127 = some suffix1128 := by decide +kernel

private theorem ok_root_10_9_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_10_9_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_10_9_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix1130 = some suffix1153 := by decide +kernel

private theorem ok_root_10_9_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix1153 = some suffix1154 := by decide +kernel

private theorem ok_root_10_9_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix1154 = some suffix1155 := by decide +kernel

private theorem ok_root_10_9_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix1155 = some suffix1171 := by decide +kernel

private theorem ok_root_10_9_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix1171 = some suffix1190 := by decide +kernel

private theorem ok_root_10_9_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix1190 = some suffix1223 := by decide +kernel

private theorem ok_root_10_9_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix1223 = some suffix1252 := by decide +kernel

private theorem ok_root_10_9_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix1252 = some suffix1285 := by decide +kernel

private theorem ok_root_10_9_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix1285 = some suffix1318 := by decide +kernel

private theorem ok_root_10_9_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix1318 = some suffix1348 := by decide +kernel

private theorem ok_root_10_9_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix1348 = some suffix1374 := by decide +kernel

private theorem ok_root_10_9_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix1374 = some suffix1407 := by decide +kernel

private theorem ok_root_10_9_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix1407 = some suffix1440 := by decide +kernel

private theorem ok_root_10_9_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix1440 = some suffix1441 := by decide +kernel

private theorem ok_root_10_9_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix1441 = some suffix1442 := by decide +kernel

private theorem ok_root_10_9_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix1442 = some suffix1475 := by decide +kernel

private theorem ok_root_10_9_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix1475 = some suffix1508 := by decide +kernel

private theorem ok_root_10_9_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix1508 = some suffix1519 := by decide +kernel

private theorem ok_root_10_9_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix1519 = some suffix1537 := by decide +kernel

private theorem ok_root_10_9_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix1537 = some suffix1567 := by decide +kernel

private theorem ok_root_10_9_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix1567 = some suffix1600 := by decide +kernel

private theorem ok_root_10_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.r suffix995 = some suffix1600 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.l T4_9.l T5_2.r suffix996 = some suffix1600
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_10_9_2_b1_b0
            · exact ok_root_10_9_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_10_9_2_b1_b2
            · exact ok_root_10_9_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
            · exact ok_root_10_9_2_b1_b4
            · exact ok_root_10_9_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_10_9_2_b1_b6
            · exact ok_root_10_9_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_10_9_2_b1_b8
            · exact ok_root_10_9_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_10_9_2_b1_b10
            · exact ok_root_10_9_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1154)
            · exact ok_root_10_9_2_b1_b12
            · exact ok_root_10_9_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_10_9_2_b1_b14
            · exact ok_root_10_9_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_10_9_2_b1_b16
            · exact ok_root_10_9_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_10_9_2_b1_b18
            · exact ok_root_10_9_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
            · exact ok_root_10_9_2_b1_b20
            · exact ok_root_10_9_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_10_9_2_b1_b22
            · exact ok_root_10_9_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1441)
            · exact ok_root_10_9_2_b1_b24
            · exact ok_root_10_9_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
            · exact ok_root_10_9_2_b1_b26
            · exact ok_root_10_9_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
            · exact ok_root_10_9_2_b1_b28
            · exact ok_root_10_9_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_10_9_2_b1_b30
            · exact ok_root_10_9_2_b1_b31

private theorem ok_root_10_9_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_9.r T5_2.l suffix1600 = some suffix1709 := by decide +kernel

private theorem ok_root_10_9_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l suffix1710 = some suffix1743 := by decide +kernel

private theorem ok_root_10_9_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r suffix1743 = some suffix1775 := by decide +kernel

private theorem ok_root_10_9_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l suffix1775 = some suffix1801 := by decide +kernel

private theorem ok_root_10_9_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r suffix1801 = some suffix1802 := by decide +kernel

private theorem ok_root_10_9_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l suffix1802 = some suffix1835 := by decide +kernel

private theorem ok_root_10_9_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r suffix1835 = some suffix1866 := by decide +kernel

private theorem ok_root_10_9_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l suffix1866 = some suffix1899 := by decide +kernel

private theorem ok_root_10_9_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r suffix1899 = some suffix1926 := by decide +kernel

private theorem ok_root_10_9_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l suffix1926 = some suffix1927 := by decide +kernel

private theorem ok_root_10_9_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r suffix1927 = some suffix1960 := by decide +kernel

private theorem ok_root_10_9_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l suffix1960 = some suffix1961 := by decide +kernel

private theorem ok_root_10_9_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r suffix1961 = some suffix1962 := by decide +kernel

private theorem ok_root_10_9_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l suffix1962 = some suffix1992 := by decide +kernel

private theorem ok_root_10_9_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r suffix1992 = some suffix2024 := by decide +kernel

private theorem ok_root_10_9_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l suffix2024 = some suffix2054 := by decide +kernel

private theorem ok_root_10_9_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.r suffix2054 = some suffix2087 := by decide +kernel

private theorem ok_root_10_9_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l suffix2087 = some suffix2120 := by decide +kernel

private theorem ok_root_10_9_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r suffix2120 = some suffix2153 := by decide +kernel

private theorem ok_root_10_9_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l suffix2153 = some suffix2186 := by decide +kernel

private theorem ok_root_10_9_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r suffix2186 = some suffix2218 := by decide +kernel

private theorem ok_root_10_9_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l suffix2218 = some suffix2251 := by decide +kernel

private theorem ok_root_10_9_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r suffix2251 = some suffix2284 := by decide +kernel

private theorem ok_root_10_9_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l suffix2284 = some suffix2317 := by decide +kernel

private theorem ok_root_10_9_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r suffix2317 = some suffix2350 := by decide +kernel

private theorem ok_root_10_9_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l suffix2350 = some suffix2383 := by decide +kernel

private theorem ok_root_10_9_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r suffix2383 = some suffix2416 := by decide +kernel

private theorem ok_root_10_9_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l suffix2416 = some suffix2449 := by decide +kernel

private theorem ok_root_10_9_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r suffix2449 = some suffix2482 := by decide +kernel

private theorem ok_root_10_9_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l suffix2482 = some suffix2515 := by decide +kernel

private theorem ok_root_10_9_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r suffix2515 = some suffix2548 := by decide +kernel

private theorem ok_root_10_9_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l suffix2548 = some suffix2581 := by decide +kernel

private theorem ok_root_10_9_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.r suffix2581 = some suffix2614 := by decide +kernel

private theorem ok_root_10_9_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_9.r T5_2.r suffix1709 = some suffix2614 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.l T4_9.r T5_2.r suffix1710 = some suffix2614
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2087)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
            · exact ok_root_10_9_2_b3_b0
            · exact ok_root_10_9_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_10_9_2_b3_b2
            · exact ok_root_10_9_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_10_9_2_b3_b4
            · exact ok_root_10_9_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
            · exact ok_root_10_9_2_b3_b6
            · exact ok_root_10_9_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_10_9_2_b3_b8
            · exact ok_root_10_9_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_10_9_2_b3_b10
            · exact ok_root_10_9_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1992)
            · exact ok_root_10_9_2_b3_b12
            · exact ok_root_10_9_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_10_9_2_b3_b14
            · exact ok_root_10_9_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2350)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_10_9_2_b3_b16
            · exact ok_root_10_9_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
            · exact ok_root_10_9_2_b3_b18
            · exact ok_root_10_9_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_10_9_2_b3_b20
            · exact ok_root_10_9_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
            · exact ok_root_10_9_2_b3_b22
            · exact ok_root_10_9_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_10_9_2_b3_b24
            · exact ok_root_10_9_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2449)
            · exact ok_root_10_9_2_b3_b26
            · exact ok_root_10_9_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_10_9_2_b3_b28
            · exact ok_root_10_9_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_10_9_2_b3_b30
            · exact ok_root_10_9_2_b3_b31

private theorem ok_root_10_9_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_9.l T5_2.l suffix2614 = some suffix2619 := by decide +kernel

private theorem ok_root_10_9_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_9.l T5_2.r suffix2619 = some suffix2745 := by decide +kernel

private theorem ok_root_10_9_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_9.r T5_2.l suffix2745 = some suffix2754 := by decide +kernel

private theorem ok_root_10_9_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.l suffix2755 = some suffix2770 := by decide +kernel

private theorem ok_root_10_9_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.r suffix2770 = some suffix2779 := by decide +kernel

private theorem ok_root_10_9_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.l suffix2779 = some suffix2780 := by decide +kernel

private theorem ok_root_10_9_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.r suffix2780 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.l suffix2790 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.r suffix2790 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.l suffix2790 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.r suffix2790 = some suffix2790 := by decide +kernel

private theorem ok_root_10_9_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.l suffix2790 = some suffix2791 := by decide +kernel

private theorem ok_root_10_9_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.r suffix2791 = some suffix2804 := by decide +kernel

private theorem ok_root_10_9_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.l suffix2804 = some suffix2805 := by decide +kernel

private theorem ok_root_10_9_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.r suffix2805 = some suffix2806 := by decide +kernel

private theorem ok_root_10_9_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.l suffix2806 = some suffix2806 := by decide +kernel

private theorem ok_root_10_9_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.r suffix2806 = some suffix2806 := by decide +kernel

private theorem ok_root_10_9_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.l suffix2806 = some suffix2806 := by decide +kernel

private theorem ok_root_10_9_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.r suffix2806 = some suffix2807 := by decide +kernel

private theorem ok_root_10_9_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.l suffix2807 = some suffix2840 := by decide +kernel

private theorem ok_root_10_9_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.r suffix2840 = some suffix2871 := by decide +kernel

private theorem ok_root_10_9_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.l suffix2871 = some suffix2903 := by decide +kernel

private theorem ok_root_10_9_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.r suffix2903 = some suffix2935 := by decide +kernel

private theorem ok_root_10_9_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.l suffix2935 = some suffix2936 := by decide +kernel

private theorem ok_root_10_9_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.r suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_10_9_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.l suffix2937 = some suffix2938 := by decide +kernel

private theorem ok_root_10_9_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.r suffix2938 = some suffix2939 := by decide +kernel

private theorem ok_root_10_9_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.l suffix2939 = some suffix2970 := by decide +kernel

private theorem ok_root_10_9_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.r suffix2970 = some suffix3003 := by decide +kernel

private theorem ok_root_10_9_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.l suffix3003 = some suffix3034 := by decide +kernel

private theorem ok_root_10_9_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.r suffix3034 = some suffix3067 := by decide +kernel

private theorem ok_root_10_9_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.l suffix3067 = some suffix3068 := by decide +kernel

private theorem ok_root_10_9_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.r suffix3068 = some suffix3069 := by decide +kernel

private theorem ok_root_10_9_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.l suffix3069 = some suffix3070 := by decide +kernel

private theorem ok_root_10_9_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.r suffix3070 = some suffix3071 := by decide +kernel

private theorem ok_root_10_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_9.r T5_2.r suffix2754 = some suffix3071 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.r T4_9.r T5_2.r suffix2755 = some suffix3071
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2770)
            · exact ok_root_10_9_2_b7_b0
            · exact ok_root_10_9_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
            · exact ok_root_10_9_2_b7_b2
            · exact ok_root_10_9_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_2_b7_b4
            · exact ok_root_10_9_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_2_b7_b6
            · exact ok_root_10_9_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2791)
            · exact ok_root_10_9_2_b7_b8
            · exact ok_root_10_9_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_10_9_2_b7_b10
            · exact ok_root_10_9_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_10_9_2_b7_b12
            · exact ok_root_10_9_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_10_9_2_b7_b14
            · exact ok_root_10_9_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2939)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_10_9_2_b7_b16
            · exact ok_root_10_9_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2903)
            · exact ok_root_10_9_2_b7_b18
            · exact ok_root_10_9_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_10_9_2_b7_b20
            · exact ok_root_10_9_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_10_9_2_b7_b22
            · exact ok_root_10_9_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_10_9_2_b7_b24
            · exact ok_root_10_9_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_10_9_2_b7_b26
            · exact ok_root_10_9_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_10_9_2_b7_b28
            · exact ok_root_10_9_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_10_9_2_b7_b30
            · exact ok_root_10_9_2_b7_b31

private theorem ok_root_10_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.l suffix3071 = some suffix3072 := by decide +kernel

private theorem ok_root_10_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_2.r suffix3072 = some suffix3119 := by decide +kernel

private theorem ok_root_10_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.l suffix3119 = some suffix3120 := by decide +kernel

private theorem ok_root_10_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_2.r suffix3120 = some suffix3306 := by decide +kernel

private theorem ok_root_10_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.l suffix3306 = some suffix3306 := by decide +kernel

private theorem ok_root_10_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_2.r suffix3306 = some suffix3319 := by decide +kernel

private theorem ok_root_10_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.l suffix3319 = some suffix3320 := by decide +kernel

private theorem ok_root_10_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_2.r suffix3320 = some suffix3392 := by decide +kernel

private theorem ok_root_10_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.l suffix3392 = some suffix3494 := by decide +kernel

private theorem ok_root_10_9_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix3495 = some suffix3528 := by decide +kernel

private theorem ok_root_10_9_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix3528 = some suffix3560 := by decide +kernel

private theorem ok_root_10_9_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix3560 = some suffix3593 := by decide +kernel

private theorem ok_root_10_9_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix3593 = some suffix3626 := by decide +kernel

private theorem ok_root_10_9_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix3626 = some suffix3659 := by decide +kernel

private theorem ok_root_10_9_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix3659 = some suffix3692 := by decide +kernel

private theorem ok_root_10_9_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix3692 = some suffix3725 := by decide +kernel

private theorem ok_root_10_9_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix3725 = some suffix3758 := by decide +kernel

private theorem ok_root_10_9_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix3758 = some suffix3759 := by decide +kernel

private theorem ok_root_10_9_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix3759 = some suffix3760 := by decide +kernel

private theorem ok_root_10_9_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix3760 = some suffix3793 := by decide +kernel

private theorem ok_root_10_9_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix3793 = some suffix3826 := by decide +kernel

private theorem ok_root_10_9_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix3826 = some suffix3852 := by decide +kernel

private theorem ok_root_10_9_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix3852 = some suffix3884 := by decide +kernel

private theorem ok_root_10_9_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix3884 = some suffix3917 := by decide +kernel

private theorem ok_root_10_9_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix3917 = some suffix3950 := by decide +kernel

private theorem ok_root_10_9_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.l suffix3950 = some suffix3951 := by decide +kernel

private theorem ok_root_10_9_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_2.r.r suffix3951 = some suffix3952 := by decide +kernel

private theorem ok_root_10_9_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.l suffix3952 = some suffix3980 := by decide +kernel

private theorem ok_root_10_9_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_2.r.r suffix3980 = some suffix4012 := by decide +kernel

private theorem ok_root_10_9_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.l suffix4012 = some suffix4013 := by decide +kernel

private theorem ok_root_10_9_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_2.r.r suffix4013 = some suffix4043 := by decide +kernel

private theorem ok_root_10_9_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.l suffix4043 = some suffix4076 := by decide +kernel

private theorem ok_root_10_9_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_2.r.r suffix4076 = some suffix4109 := by decide +kernel

private theorem ok_root_10_9_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.l suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_10_9_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_2.r.r suffix4110 = some suffix4111 := by decide +kernel

private theorem ok_root_10_9_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.l suffix4111 = some suffix4135 := by decide +kernel

private theorem ok_root_10_9_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_2.r.r suffix4135 = some suffix4168 := by decide +kernel

private theorem ok_root_10_9_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.l suffix4168 = some suffix4169 := by decide +kernel

private theorem ok_root_10_9_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_2.r.r suffix4169 = some suffix4202 := by decide +kernel

private theorem ok_root_10_9_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.l suffix4202 = some suffix4235 := by decide +kernel

private theorem ok_root_10_9_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_2.r.r suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_10_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.r suffix3494 = some suffix4268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.l T5_2.r suffix3495 = some suffix4268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3950)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
            · exact ok_root_10_9_2_b17_b0
            · exact ok_root_10_9_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3593)
            · exact ok_root_10_9_2_b17_b2
            · exact ok_root_10_9_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3659)
            · exact ok_root_10_9_2_b17_b4
            · exact ok_root_10_9_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_10_9_2_b17_b6
            · exact ok_root_10_9_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_10_9_2_b17_b8
            · exact ok_root_10_9_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
            · exact ok_root_10_9_2_b17_b10
            · exact ok_root_10_9_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
            · exact ok_root_10_9_2_b17_b12
            · exact ok_root_10_9_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_10_9_2_b17_b14
            · exact ok_root_10_9_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
            · exact ok_root_10_9_2_b17_b16
            · exact ok_root_10_9_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_10_9_2_b17_b18
            · exact ok_root_10_9_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4013)
            · exact ok_root_10_9_2_b17_b20
            · exact ok_root_10_9_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
            · exact ok_root_10_9_2_b17_b22
            · exact ok_root_10_9_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
            · exact ok_root_10_9_2_b17_b24
            · exact ok_root_10_9_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4135)
            · exact ok_root_10_9_2_b17_b26
            · exact ok_root_10_9_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
            · exact ok_root_10_9_2_b17_b28
            · exact ok_root_10_9_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_10_9_2_b17_b30
            · exact ok_root_10_9_2_b17_b31

private theorem ok_root_10_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_2.l suffix4268 = some suffix4347 := by decide +kernel

private theorem ok_root_10_9_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l suffix4348 = some suffix4381 := by decide +kernel

private theorem ok_root_10_9_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r suffix4381 = some suffix4414 := by decide +kernel

private theorem ok_root_10_9_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l suffix4414 = some suffix4443 := by decide +kernel

private theorem ok_root_10_9_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r suffix4443 = some suffix4476 := by decide +kernel

private theorem ok_root_10_9_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l suffix4476 = some suffix4509 := by decide +kernel

private theorem ok_root_10_9_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r suffix4509 = some suffix4542 := by decide +kernel

private theorem ok_root_10_9_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l suffix4542 = some suffix4575 := by decide +kernel

private theorem ok_root_10_9_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r suffix4575 = some suffix4608 := by decide +kernel

private theorem ok_root_10_9_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l suffix4608 = some suffix4641 := by decide +kernel

private theorem ok_root_10_9_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r suffix4641 = some suffix4674 := by decide +kernel

private theorem ok_root_10_9_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l suffix4674 = some suffix4703 := by decide +kernel

private theorem ok_root_10_9_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r suffix4703 = some suffix4736 := by decide +kernel

private theorem ok_root_10_9_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l suffix4736 = some suffix4769 := by decide +kernel

private theorem ok_root_10_9_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r suffix4769 = some suffix4802 := by decide +kernel

private theorem ok_root_10_9_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l suffix4802 = some suffix4835 := by decide +kernel

private theorem ok_root_10_9_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.r suffix4835 = some suffix4868 := by decide +kernel

private theorem ok_root_10_9_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.l suffix4868 = some suffix4888 := by decide +kernel

private theorem ok_root_10_9_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_2.r.r suffix4888 = some suffix4921 := by decide +kernel

private theorem ok_root_10_9_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.l suffix4921 = some suffix4931 := by decide +kernel

private theorem ok_root_10_9_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_2.r.r suffix4931 = some suffix4954 := by decide +kernel

private theorem ok_root_10_9_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.l suffix4954 = some suffix4987 := by decide +kernel

private theorem ok_root_10_9_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_2.r.r suffix4987 = some suffix5020 := by decide +kernel

private theorem ok_root_10_9_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.l suffix5020 = some suffix5044 := by decide +kernel

private theorem ok_root_10_9_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_2.r.r suffix5044 = some suffix5077 := by decide +kernel

private theorem ok_root_10_9_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.l suffix5077 = some suffix5101 := by decide +kernel

private theorem ok_root_10_9_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_2.r.r suffix5101 = some suffix5134 := by decide +kernel

private theorem ok_root_10_9_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.l suffix5134 = some suffix5135 := by decide +kernel

private theorem ok_root_10_9_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_2.r.r suffix5135 = some suffix5166 := by decide +kernel

private theorem ok_root_10_9_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.l suffix5166 = some suffix5199 := by decide +kernel

private theorem ok_root_10_9_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.l T5_2.r.r suffix5199 = some suffix5232 := by decide +kernel

private theorem ok_root_10_9_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.l suffix5232 = some suffix5260 := by decide +kernel

private theorem ok_root_10_9_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.r T5_2.r.r suffix5260 = some suffix5293 := by decide +kernel

private theorem ok_root_10_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_2.r suffix4347 = some suffix5293 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.r T5_2.r suffix4348 = some suffix5293
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
            · exact ok_root_10_9_2_b19_b0
            · exact ok_root_10_9_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4443)
            · exact ok_root_10_9_2_b19_b2
            · exact ok_root_10_9_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
            · exact ok_root_10_9_2_b19_b4
            · exact ok_root_10_9_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
            · exact ok_root_10_9_2_b19_b6
            · exact ok_root_10_9_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
            · exact ok_root_10_9_2_b19_b8
            · exact ok_root_10_9_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_10_9_2_b19_b10
            · exact ok_root_10_9_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4769)
            · exact ok_root_10_9_2_b19_b12
            · exact ok_root_10_9_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4835)
            · exact ok_root_10_9_2_b19_b14
            · exact ok_root_10_9_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4888)
            · exact ok_root_10_9_2_b19_b16
            · exact ok_root_10_9_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
            · exact ok_root_10_9_2_b19_b18
            · exact ok_root_10_9_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
            · exact ok_root_10_9_2_b19_b20
            · exact ok_root_10_9_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
            · exact ok_root_10_9_2_b19_b22
            · exact ok_root_10_9_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
            · exact ok_root_10_9_2_b19_b24
            · exact ok_root_10_9_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
            · exact ok_root_10_9_2_b19_b26
            · exact ok_root_10_9_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
            · exact ok_root_10_9_2_b19_b28
            · exact ok_root_10_9_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_10_9_2_b19_b30
            · exact ok_root_10_9_2_b19_b31

private theorem ok_root_10_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_9.l T5_2.l suffix5293 = some suffix5303 := by decide +kernel

private theorem ok_root_10_9_2_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.l.l T5_2.r.l suffix5304 = some suffix5305 := by decide +kernel

private theorem ok_root_10_9_2_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.l.l T5_2.r.r suffix5305 = some suffix5327 := by decide +kernel

private theorem ok_root_10_9_2_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.l.r T5_2.r.l suffix5327 = some suffix5360 := by decide +kernel

private theorem ok_root_10_9_2_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.l.r T5_2.r.r suffix5360 = some suffix5393 := by decide +kernel

private theorem ok_root_10_9_2_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.l.l T5_2.r.l suffix5393 = some suffix5394 := by decide +kernel

private theorem ok_root_10_9_2_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.l.l T5_2.r.r suffix5394 = some suffix5395 := by decide +kernel

private theorem ok_root_10_9_2_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.l.r T5_2.r.l suffix5395 = some suffix5396 := by decide +kernel

private theorem ok_root_10_9_2_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.l.r T5_2.r.r suffix5396 = some suffix5397 := by decide +kernel

private theorem ok_root_10_9_2_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.l.l T5_2.r.l suffix5397 = some suffix5398 := by decide +kernel

private theorem ok_root_10_9_2_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.l.l T5_2.r.r suffix5398 = some suffix5416 := by decide +kernel

private theorem ok_root_10_9_2_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.l.r T5_2.r.l suffix5416 = some suffix5446 := by decide +kernel

private theorem ok_root_10_9_2_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.l.r T5_2.r.r suffix5446 = some suffix5479 := by decide +kernel

private theorem ok_root_10_9_2_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.l.l T5_2.r.l suffix5479 = some suffix5479 := by decide +kernel

private theorem ok_root_10_9_2_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.l.l T5_2.r.r suffix5479 = some suffix5480 := by decide +kernel

private theorem ok_root_10_9_2_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.l.r T5_2.r.l suffix5480 = some suffix5481 := by decide +kernel

private theorem ok_root_10_9_2_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.l.r T5_2.r.r suffix5481 = some suffix5482 := by decide +kernel

private theorem ok_root_10_9_2_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.l.l T5_2.r.l suffix5482 = some suffix5483 := by decide +kernel

private theorem ok_root_10_9_2_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.l.l T5_2.r.r suffix5483 = some suffix5484 := by decide +kernel

private theorem ok_root_10_9_2_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.l.r T5_2.r.l suffix5484 = some suffix5516 := by decide +kernel

private theorem ok_root_10_9_2_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.l.r T5_2.r.r suffix5516 = some suffix5549 := by decide +kernel

private theorem ok_root_10_9_2_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.l.l T5_2.r.l suffix5549 = some suffix5550 := by decide +kernel

private theorem ok_root_10_9_2_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.l.l T5_2.r.r suffix5550 = some suffix5551 := by decide +kernel

private theorem ok_root_10_9_2_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.l.r T5_2.r.l suffix5551 = some suffix5552 := by decide +kernel

private theorem ok_root_10_9_2_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.l.r T5_2.r.r suffix5552 = some suffix5553 := by decide +kernel

private theorem ok_root_10_9_2_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.l.l T5_2.r.l suffix5553 = some suffix5554 := by decide +kernel

private theorem ok_root_10_9_2_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.l.l T5_2.r.r suffix5554 = some suffix5555 := by decide +kernel

private theorem ok_root_10_9_2_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.l.r T5_2.r.l suffix5555 = some suffix5586 := by decide +kernel

private theorem ok_root_10_9_2_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.l.r T5_2.r.r suffix5586 = some suffix5619 := by decide +kernel

private theorem ok_root_10_9_2_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.l.l T5_2.r.l suffix5619 = some suffix5620 := by decide +kernel

private theorem ok_root_10_9_2_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.l.l T5_2.r.r suffix5620 = some suffix5621 := by decide +kernel

private theorem ok_root_10_9_2_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.l.r T5_2.r.l suffix5621 = some suffix5622 := by decide +kernel

private theorem ok_root_10_9_2_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.l.r T5_2.r.r suffix5622 = some suffix5623 := by decide +kernel

private theorem ok_root_10_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_9.l T5_2.r suffix5303 = some suffix5623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.r T4_9.l T5_2.r suffix5304 = some suffix5623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
            · exact ok_root_10_9_2_b21_b0
            · exact ok_root_10_9_2_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
            · exact ok_root_10_9_2_b21_b2
            · exact ok_root_10_9_2_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
            · exact ok_root_10_9_2_b21_b4
            · exact ok_root_10_9_2_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_10_9_2_b21_b6
            · exact ok_root_10_9_2_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5398)
            · exact ok_root_10_9_2_b21_b8
            · exact ok_root_10_9_2_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
            · exact ok_root_10_9_2_b21_b10
            · exact ok_root_10_9_2_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_10_9_2_b21_b12
            · exact ok_root_10_9_2_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
            · exact ok_root_10_9_2_b21_b14
            · exact ok_root_10_9_2_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5483)
            · exact ok_root_10_9_2_b21_b16
            · exact ok_root_10_9_2_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5516)
            · exact ok_root_10_9_2_b21_b18
            · exact ok_root_10_9_2_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5550)
            · exact ok_root_10_9_2_b21_b20
            · exact ok_root_10_9_2_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
            · exact ok_root_10_9_2_b21_b22
            · exact ok_root_10_9_2_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5554)
            · exact ok_root_10_9_2_b21_b24
            · exact ok_root_10_9_2_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
            · exact ok_root_10_9_2_b21_b26
            · exact ok_root_10_9_2_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5620)
            · exact ok_root_10_9_2_b21_b28
            · exact ok_root_10_9_2_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5622)
            · exact ok_root_10_9_2_b21_b30
            · exact ok_root_10_9_2_b21_b31

private theorem ok_root_10_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_9.r T5_2.l suffix5623 = some suffix5633 := by decide +kernel

private theorem ok_root_10_9_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.l suffix5634 = some suffix5667 := by decide +kernel

private theorem ok_root_10_9_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.r suffix5667 = some suffix5700 := by decide +kernel

private theorem ok_root_10_9_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.l suffix5700 = some suffix5729 := by decide +kernel

private theorem ok_root_10_9_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.r suffix5729 = some suffix5762 := by decide +kernel

private theorem ok_root_10_9_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.l suffix5762 = some suffix5763 := by decide +kernel

private theorem ok_root_10_9_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.r suffix5763 = some suffix5764 := by decide +kernel

private theorem ok_root_10_9_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.l suffix5764 = some suffix5765 := by decide +kernel

private theorem ok_root_10_9_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.r suffix5765 = some suffix5766 := by decide +kernel

private theorem ok_root_10_9_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.l suffix5766 = some suffix5799 := by decide +kernel

private theorem ok_root_10_9_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.r suffix5799 = some suffix5832 := by decide +kernel

private theorem ok_root_10_9_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.l suffix5832 = some suffix5865 := by decide +kernel

private theorem ok_root_10_9_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.r suffix5865 = some suffix5898 := by decide +kernel

private theorem ok_root_10_9_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.l suffix5898 = some suffix5899 := by decide +kernel

private theorem ok_root_10_9_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.r suffix5899 = some suffix5900 := by decide +kernel

private theorem ok_root_10_9_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.l suffix5900 = some suffix5901 := by decide +kernel

private theorem ok_root_10_9_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.r suffix5901 = some suffix5902 := by decide +kernel

private theorem ok_root_10_9_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.l suffix5902 = some suffix5934 := by decide +kernel

private theorem ok_root_10_9_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.l T5_2.r.r suffix5934 = some suffix5967 := by decide +kernel

private theorem ok_root_10_9_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.l suffix5967 = some suffix5983 := by decide +kernel

private theorem ok_root_10_9_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.r T5_2.r.r suffix5983 = some suffix6013 := by decide +kernel

private theorem ok_root_10_9_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.l suffix6013 = some suffix6014 := by decide +kernel

private theorem ok_root_10_9_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.l T5_2.r.r suffix6014 = some suffix6015 := by decide +kernel

private theorem ok_root_10_9_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.l suffix6015 = some suffix6016 := by decide +kernel

private theorem ok_root_10_9_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.r T5_2.r.r suffix6016 = some suffix6017 := by decide +kernel

private theorem ok_root_10_9_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.l suffix6017 = some suffix6050 := by decide +kernel

private theorem ok_root_10_9_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.l T5_2.r.r suffix6050 = some suffix6083 := by decide +kernel

private theorem ok_root_10_9_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.l suffix6083 = some suffix6111 := by decide +kernel

private theorem ok_root_10_9_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.r T5_2.r.r suffix6111 = some suffix6144 := by decide +kernel

private theorem ok_root_10_9_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.l suffix6144 = some suffix6145 := by decide +kernel

private theorem ok_root_10_9_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.l T5_2.r.r suffix6145 = some suffix6146 := by decide +kernel

private theorem ok_root_10_9_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.l suffix6146 = some suffix6147 := by decide +kernel

private theorem ok_root_10_9_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.r T5_2.r.r suffix6147 = some suffix6148 := by decide +kernel

private theorem ok_root_10_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_9.r T5_2.r suffix5633 = some suffix6148 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.r T4_9.r T5_2.r suffix5634 = some suffix6148
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
            · exact ok_root_10_9_2_b23_b0
            · exact ok_root_10_9_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_10_9_2_b23_b2
            · exact ok_root_10_9_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
            · exact ok_root_10_9_2_b23_b4
            · exact ok_root_10_9_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
            · exact ok_root_10_9_2_b23_b6
            · exact ok_root_10_9_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
            · exact ok_root_10_9_2_b23_b8
            · exact ok_root_10_9_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5865)
            · exact ok_root_10_9_2_b23_b10
            · exact ok_root_10_9_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5899)
            · exact ok_root_10_9_2_b23_b12
            · exact ok_root_10_9_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
            · exact ok_root_10_9_2_b23_b14
            · exact ok_root_10_9_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6017)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5934)
            · exact ok_root_10_9_2_b23_b16
            · exact ok_root_10_9_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5983)
            · exact ok_root_10_9_2_b23_b18
            · exact ok_root_10_9_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_10_9_2_b23_b20
            · exact ok_root_10_9_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6016)
            · exact ok_root_10_9_2_b23_b22
            · exact ok_root_10_9_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
            · exact ok_root_10_9_2_b23_b24
            · exact ok_root_10_9_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
            · exact ok_root_10_9_2_b23_b26
            · exact ok_root_10_9_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
            · exact ok_root_10_9_2_b23_b28
            · exact ok_root_10_9_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6147)
            · exact ok_root_10_9_2_b23_b30
            · exact ok_root_10_9_2_b23_b31

private theorem ok_root_10_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_9.l T5_2.l suffix6148 = some suffix6149 := by decide +kernel

private theorem ok_root_10_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_9.l T5_2.r suffix6149 = some suffix6269 := by decide +kernel

private theorem ok_root_10_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_9.r T5_2.l suffix6269 = some suffix6270 := by decide +kernel

private theorem ok_root_10_9_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.l T5_2.r.l suffix6271 = some suffix6272 := by decide +kernel

private theorem ok_root_10_9_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.l T5_2.r.r suffix6272 = some suffix6305 := by decide +kernel

private theorem ok_root_10_9_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.r T5_2.r.l suffix6305 = some suffix6306 := by decide +kernel

private theorem ok_root_10_9_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.r T5_2.r.r suffix6306 = some suffix6339 := by decide +kernel

private theorem ok_root_10_9_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.l T5_2.r.l suffix6339 = some suffix6340 := by decide +kernel

private theorem ok_root_10_9_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.l T5_2.r.r suffix6340 = some suffix6373 := by decide +kernel

private theorem ok_root_10_9_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.r T5_2.r.l suffix6373 = some suffix6374 := by decide +kernel

private theorem ok_root_10_9_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.r T5_2.r.r suffix6374 = some suffix6407 := by decide +kernel

private theorem ok_root_10_9_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.l T5_2.r.l suffix6407 = some suffix6407 := by decide +kernel

private theorem ok_root_10_9_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.l T5_2.r.r suffix6407 = some suffix6408 := by decide +kernel

private theorem ok_root_10_9_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.r T5_2.r.l suffix6408 = some suffix6408 := by decide +kernel

private theorem ok_root_10_9_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.r T5_2.r.r suffix6408 = some suffix6409 := by decide +kernel

private theorem ok_root_10_9_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.l T5_2.r.l suffix6409 = some suffix6410 := by decide +kernel

private theorem ok_root_10_9_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.l T5_2.r.r suffix6410 = some suffix6411 := by decide +kernel

private theorem ok_root_10_9_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.r T5_2.r.l suffix6411 = some suffix6412 := by decide +kernel

private theorem ok_root_10_9_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.r T5_2.r.r suffix6412 = some suffix6413 := by decide +kernel

private theorem ok_root_10_9_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.l T5_2.r.l suffix6413 = some suffix6414 := by decide +kernel

private theorem ok_root_10_9_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.l T5_2.r.r suffix6414 = some suffix6445 := by decide +kernel

private theorem ok_root_10_9_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.r T5_2.r.l suffix6445 = some suffix6446 := by decide +kernel

private theorem ok_root_10_9_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.r T5_2.r.r suffix6446 = some suffix6471 := by decide +kernel

private theorem ok_root_10_9_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.l T5_2.r.l suffix6471 = some suffix6472 := by decide +kernel

private theorem ok_root_10_9_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.l T5_2.r.r suffix6472 = some suffix6505 := by decide +kernel

private theorem ok_root_10_9_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.r T5_2.r.l suffix6505 = some suffix6506 := by decide +kernel

private theorem ok_root_10_9_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.r T5_2.r.r suffix6506 = some suffix6539 := by decide +kernel

private theorem ok_root_10_9_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.l T5_2.r.l suffix6539 = some suffix6539 := by decide +kernel

private theorem ok_root_10_9_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.l T5_2.r.r suffix6539 = some suffix6540 := by decide +kernel

private theorem ok_root_10_9_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.r T5_2.r.l suffix6540 = some suffix6540 := by decide +kernel

private theorem ok_root_10_9_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.r T5_2.r.r suffix6540 = some suffix6541 := by decide +kernel

private theorem ok_root_10_9_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.l T5_2.r.l suffix6541 = some suffix6542 := by decide +kernel

private theorem ok_root_10_9_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.l T5_2.r.r suffix6542 = some suffix6543 := by decide +kernel

private theorem ok_root_10_9_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.r T5_2.r.l suffix6543 = some suffix6544 := by decide +kernel

private theorem ok_root_10_9_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.r T5_2.r.r suffix6544 = some suffix6545 := by decide +kernel

private theorem ok_root_10_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_9.r T5_2.r suffix6270 = some suffix6545 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.r T3_10.l T4_9.r T5_2.r suffix6271 = some suffix6545
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6413)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6272)
            · exact ok_root_10_9_2_b27_b0
            · exact ok_root_10_9_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6306)
            · exact ok_root_10_9_2_b27_b2
            · exact ok_root_10_9_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6340)
            · exact ok_root_10_9_2_b27_b4
            · exact ok_root_10_9_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6374)
            · exact ok_root_10_9_2_b27_b6
            · exact ok_root_10_9_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6407)
            · exact ok_root_10_9_2_b27_b8
            · exact ok_root_10_9_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
            · exact ok_root_10_9_2_b27_b10
            · exact ok_root_10_9_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
            · exact ok_root_10_9_2_b27_b12
            · exact ok_root_10_9_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6412)
            · exact ok_root_10_9_2_b27_b14
            · exact ok_root_10_9_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6414)
            · exact ok_root_10_9_2_b27_b16
            · exact ok_root_10_9_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6446)
            · exact ok_root_10_9_2_b27_b18
            · exact ok_root_10_9_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6472)
            · exact ok_root_10_9_2_b27_b20
            · exact ok_root_10_9_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_10_9_2_b27_b22
            · exact ok_root_10_9_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
            · exact ok_root_10_9_2_b27_b24
            · exact ok_root_10_9_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
            · exact ok_root_10_9_2_b27_b26
            · exact ok_root_10_9_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6542)
            · exact ok_root_10_9_2_b27_b28
            · exact ok_root_10_9_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6544)
            · exact ok_root_10_9_2_b27_b30
            · exact ok_root_10_9_2_b27_b31

private theorem ok_root_10_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_9.l T5_2.l suffix6545 = some suffix6546 := by decide +kernel

private theorem ok_root_10_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_9.l T5_2.r suffix6546 = some suffix6621 := by decide +kernel

private theorem ok_root_10_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_9.r T5_2.l suffix6621 = some suffix6622 := by decide +kernel

private theorem ok_root_10_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_9.r T5_2.r suffix6622 = some suffix6779 := by decide +kernel

private theorem ok_root_10_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_2.v) T1_0 T2_7 T3_10 T4_9 T5_2 suffix893 = some suffix6779 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_9 T5_2 suffix894 = some suffix6779
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3071)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
            · exact ok_root_10_9_2_b0
            · exact ok_root_10_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
            · exact ok_root_10_9_2_b2
            · exact ok_root_10_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
            · exact ok_root_10_9_2_b4
            · exact ok_root_10_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
            · exact ok_root_10_9_2_b6
            · exact ok_root_10_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3072)
            · exact ok_root_10_9_2_b8
            · exact ok_root_10_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
            · exact ok_root_10_9_2_b10
            · exact ok_root_10_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3306)
            · exact ok_root_10_9_2_b12
            · exact ok_root_10_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_10_9_2_b14
            · exact ok_root_10_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3494)
            · exact ok_root_10_9_2_b16
            · exact ok_root_10_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
            · exact ok_root_10_9_2_b18
            · exact ok_root_10_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
            · exact ok_root_10_9_2_b20
            · exact ok_root_10_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5633)
            · exact ok_root_10_9_2_b22
            · exact ok_root_10_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6149)
            · exact ok_root_10_9_2_b24
            · exact ok_root_10_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
            · exact ok_root_10_9_2_b26
            · exact ok_root_10_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
            · exact ok_root_10_9_2_b28
            · exact ok_root_10_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
            · exact ok_root_10_9_2_b30
            · exact ok_root_10_9_2_b31

private theorem ok_root_10_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_3.l suffix6780 = some suffix6896 := by decide +kernel

private theorem ok_root_10_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_9.l T5_3.r suffix6896 = some suffix6897 := by decide +kernel

private theorem ok_root_10_9_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix6898 = some suffix6899 := by decide +kernel

private theorem ok_root_10_9_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix6899 = some suffix6899 := by decide +kernel

private theorem ok_root_10_9_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix6899 = some suffix6900 := by decide +kernel

private theorem ok_root_10_9_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix6900 = some suffix6900 := by decide +kernel

private theorem ok_root_10_9_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix6900 = some suffix6907 := by decide +kernel

private theorem ok_root_10_9_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix6907 = some suffix6907 := by decide +kernel

private theorem ok_root_10_9_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix6907 = some suffix6908 := by decide +kernel

private theorem ok_root_10_9_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix6908 = some suffix6908 := by decide +kernel

private theorem ok_root_10_9_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix6908 = some suffix6927 := by decide +kernel

private theorem ok_root_10_9_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix6927 = some suffix6928 := by decide +kernel

private theorem ok_root_10_9_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix6928 = some suffix6929 := by decide +kernel

private theorem ok_root_10_9_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r suffix6929 = some suffix6930 := by decide +kernel

private theorem ok_root_10_9_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l suffix6930 = some suffix6947 := by decide +kernel

private theorem ok_root_10_9_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r suffix6947 = some suffix6948 := by decide +kernel

private theorem ok_root_10_9_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l suffix6948 = some suffix6969 := by decide +kernel

private theorem ok_root_10_9_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r suffix6969 = some suffix6970 := by decide +kernel

private theorem ok_root_10_9_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix6970 = some suffix6971 := by decide +kernel

private theorem ok_root_10_9_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix6971 = some suffix6972 := by decide +kernel

private theorem ok_root_10_9_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix6972 = some suffix6973 := by decide +kernel

private theorem ok_root_10_9_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix6973 = some suffix6974 := by decide +kernel

private theorem ok_root_10_9_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix6974 = some suffix7005 := by decide +kernel

private theorem ok_root_10_9_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix7005 = some suffix7006 := by decide +kernel

private theorem ok_root_10_9_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix7006 = some suffix7033 := by decide +kernel

private theorem ok_root_10_9_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix7033 = some suffix7034 := by decide +kernel

private theorem ok_root_10_9_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix7034 = some suffix7067 := by decide +kernel

private theorem ok_root_10_9_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix7067 = some suffix7068 := by decide +kernel

private theorem ok_root_10_9_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix7068 = some suffix7100 := by decide +kernel

private theorem ok_root_10_9_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_10_9_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l suffix7101 = some suffix7134 := by decide +kernel

private theorem ok_root_10_9_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r suffix7134 = some suffix7153 := by decide +kernel

private theorem ok_root_10_9_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l suffix7153 = some suffix7186 := by decide +kernel

private theorem ok_root_10_9_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r suffix7186 = some suffix7206 := by decide +kernel

private theorem ok_root_10_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_9.r T5_3.l suffix6897 = some suffix7206 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.l T3_10.l T4_9.r T5_3.l suffix6898 = some suffix7206
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6899)
            · exact ok_root_10_9_3_b2_b0
            · exact ok_root_10_9_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6900)
            · exact ok_root_10_9_3_b2_b2
            · exact ok_root_10_9_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
            · exact ok_root_10_9_3_b2_b4
            · exact ok_root_10_9_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
            · exact ok_root_10_9_3_b2_b6
            · exact ok_root_10_9_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6927)
            · exact ok_root_10_9_3_b2_b8
            · exact ok_root_10_9_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6929)
            · exact ok_root_10_9_3_b2_b10
            · exact ok_root_10_9_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_10_9_3_b2_b12
            · exact ok_root_10_9_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
            · exact ok_root_10_9_3_b2_b14
            · exact ok_root_10_9_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
            · exact ok_root_10_9_3_b2_b16
            · exact ok_root_10_9_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
            · exact ok_root_10_9_3_b2_b18
            · exact ok_root_10_9_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7005)
            · exact ok_root_10_9_3_b2_b20
            · exact ok_root_10_9_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7033)
            · exact ok_root_10_9_3_b2_b22
            · exact ok_root_10_9_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
            · exact ok_root_10_9_3_b2_b24
            · exact ok_root_10_9_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
            · exact ok_root_10_9_3_b2_b26
            · exact ok_root_10_9_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_10_9_3_b2_b28
            · exact ok_root_10_9_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7186)
            · exact ok_root_10_9_3_b2_b30
            · exact ok_root_10_9_3_b2_b31

private theorem ok_root_10_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_9.r T5_3.r suffix7206 = some suffix7207 := by decide +kernel

private theorem ok_root_10_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_9.l T5_3.l suffix7207 = some suffix7228 := by decide +kernel

private theorem ok_root_10_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_9.l T5_3.r suffix7228 = some suffix7228 := by decide +kernel

private theorem ok_root_10_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_9.r T5_3.l suffix7228 = some suffix7358 := by decide +kernel

private theorem ok_root_10_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_9.r T5_3.r suffix7358 = some suffix7359 := by decide +kernel

private theorem ok_root_10_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_3.l suffix7359 = some suffix7396 := by decide +kernel

private theorem ok_root_10_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_9.l T5_3.r suffix7396 = some suffix7397 := by decide +kernel

private theorem ok_root_10_9_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix7398 = some suffix7399 := by decide +kernel

private theorem ok_root_10_9_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix7399 = some suffix7400 := by decide +kernel

private theorem ok_root_10_9_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix7400 = some suffix7401 := by decide +kernel

private theorem ok_root_10_9_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix7401 = some suffix7402 := by decide +kernel

private theorem ok_root_10_9_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix7402 = some suffix7411 := by decide +kernel

private theorem ok_root_10_9_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix7411 = some suffix7412 := by decide +kernel

private theorem ok_root_10_9_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix7412 = some suffix7413 := by decide +kernel

private theorem ok_root_10_9_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix7413 = some suffix7414 := by decide +kernel

private theorem ok_root_10_9_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix7414 = some suffix7414 := by decide +kernel

private theorem ok_root_10_9_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix7414 = some suffix7414 := by decide +kernel

private theorem ok_root_10_9_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix7414 = some suffix7415 := by decide +kernel

private theorem ok_root_10_9_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix7415 = some suffix7415 := by decide +kernel

private theorem ok_root_10_9_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix7415 = some suffix7415 := by decide +kernel

private theorem ok_root_10_9_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix7415 = some suffix7415 := by decide +kernel

private theorem ok_root_10_9_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix7415 = some suffix7416 := by decide +kernel

private theorem ok_root_10_9_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix7416 = some suffix7417 := by decide +kernel

private theorem ok_root_10_9_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix7417 = some suffix7449 := by decide +kernel

private theorem ok_root_10_9_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix7449 = some suffix7464 := by decide +kernel

private theorem ok_root_10_9_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix7464 = some suffix7497 := by decide +kernel

private theorem ok_root_10_9_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix7497 = some suffix7518 := by decide +kernel

private theorem ok_root_10_9_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix7518 = some suffix7551 := by decide +kernel

private theorem ok_root_10_9_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix7551 = some suffix7572 := by decide +kernel

private theorem ok_root_10_9_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix7572 = some suffix7605 := by decide +kernel

private theorem ok_root_10_9_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix7605 = some suffix7630 := by decide +kernel

private theorem ok_root_10_9_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix7630 = some suffix7631 := by decide +kernel

private theorem ok_root_10_9_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix7631 = some suffix7633 := by decide +kernel

private theorem ok_root_10_9_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix7633 = some suffix7634 := by decide +kernel

private theorem ok_root_10_9_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix7634 = some suffix7641 := by decide +kernel

private theorem ok_root_10_9_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix7641 = some suffix7654 := by decide +kernel

private theorem ok_root_10_9_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix7654 = some suffix7655 := by decide +kernel

private theorem ok_root_10_9_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.l.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix7655 = some suffix7680 := by decide +kernel

private theorem ok_root_10_9_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.l.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix7680 = some suffix7699 := by decide +kernel

private theorem ok_root_10_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.l suffix7397 = some suffix7699 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.l suffix7398 = some suffix7699
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7417)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7399)
            · exact ok_root_10_9_3_b10_b0
            · exact ok_root_10_9_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
            · exact ok_root_10_9_3_b10_b2
            · exact ok_root_10_9_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_10_9_3_b10_b4
            · exact ok_root_10_9_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
            · exact ok_root_10_9_3_b10_b6
            · exact ok_root_10_9_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
            · exact ok_root_10_9_3_b10_b8
            · exact ok_root_10_9_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_10_9_3_b10_b10
            · exact ok_root_10_9_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_10_9_3_b10_b12
            · exact ok_root_10_9_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7416)
            · exact ok_root_10_9_3_b10_b14
            · exact ok_root_10_9_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7630)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_10_9_3_b10_b16
            · exact ok_root_10_9_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
            · exact ok_root_10_9_3_b10_b18
            · exact ok_root_10_9_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7551)
            · exact ok_root_10_9_3_b10_b20
            · exact ok_root_10_9_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7605)
            · exact ok_root_10_9_3_b10_b22
            · exact ok_root_10_9_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7631)
            · exact ok_root_10_9_3_b10_b24
            · exact ok_root_10_9_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
            · exact ok_root_10_9_3_b10_b26
            · exact ok_root_10_9_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7654)
            · exact ok_root_10_9_3_b10_b28
            · exact ok_root_10_9_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7680)
            · exact ok_root_10_9_3_b10_b30
            · exact ok_root_10_9_3_b10_b31

private theorem ok_root_10_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_9.r T5_3.r suffix7699 = some suffix7706 := by decide +kernel

private theorem ok_root_10_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.l suffix7706 = some suffix7715 := by decide +kernel

private theorem ok_root_10_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.l T5_3.r suffix7715 = some suffix7715 := by decide +kernel

private theorem ok_root_10_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.l suffix7715 = some suffix7844 := by decide +kernel

private theorem ok_root_10_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_9.r T5_3.r suffix7844 = some suffix7847 := by decide +kernel

private theorem ok_root_10_9_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l suffix7848 = some suffix7849 := by decide +kernel

private theorem ok_root_10_9_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r suffix7849 = some suffix7850 := by decide +kernel

private theorem ok_root_10_9_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l suffix7850 = some suffix7851 := by decide +kernel

private theorem ok_root_10_9_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r suffix7851 = some suffix7852 := by decide +kernel

private theorem ok_root_10_9_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l suffix7852 = some suffix7853 := by decide +kernel

private theorem ok_root_10_9_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r suffix7853 = some suffix7854 := by decide +kernel

private theorem ok_root_10_9_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l suffix7854 = some suffix7887 := by decide +kernel

private theorem ok_root_10_9_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r suffix7887 = some suffix7888 := by decide +kernel

private theorem ok_root_10_9_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l suffix7888 = some suffix7901 := by decide +kernel

private theorem ok_root_10_9_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r suffix7901 = some suffix7902 := by decide +kernel

private theorem ok_root_10_9_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l suffix7902 = some suffix7935 := by decide +kernel

private theorem ok_root_10_9_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r suffix7935 = some suffix7936 := by decide +kernel

private theorem ok_root_10_9_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l suffix7936 = some suffix7957 := by decide +kernel

private theorem ok_root_10_9_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r suffix7957 = some suffix7958 := by decide +kernel

private theorem ok_root_10_9_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l suffix7958 = some suffix7991 := by decide +kernel

private theorem ok_root_10_9_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r suffix7991 = some suffix8014 := by decide +kernel

private theorem ok_root_10_9_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.l suffix8014 = some suffix8015 := by decide +kernel

private theorem ok_root_10_9_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.l T5_3.l.r suffix8015 = some suffix8015 := by decide +kernel

private theorem ok_root_10_9_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.l suffix8015 = some suffix8016 := by decide +kernel

private theorem ok_root_10_9_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.l.r T5_3.l.r suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_10_9_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.l suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_10_9_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.l T5_3.l.r suffix8018 = some suffix8019 := by decide +kernel

private theorem ok_root_10_9_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.l suffix8019 = some suffix8046 := by decide +kernel

private theorem ok_root_10_9_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.l.r T5_3.l.r suffix8046 = some suffix8047 := by decide +kernel

private theorem ok_root_10_9_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.l suffix8047 = some suffix8048 := by decide +kernel

private theorem ok_root_10_9_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.l T5_3.l.r suffix8048 = some suffix8049 := by decide +kernel

private theorem ok_root_10_9_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.l suffix8049 = some suffix8081 := by decide +kernel

private theorem ok_root_10_9_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.l.r T5_3.l.r suffix8081 = some suffix8082 := by decide +kernel

private theorem ok_root_10_9_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.l suffix8082 = some suffix8106 := by decide +kernel

private theorem ok_root_10_9_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.l T5_3.l.r suffix8106 = some suffix8107 := by decide +kernel

private theorem ok_root_10_9_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.l suffix8107 = some suffix8140 := by decide +kernel

private theorem ok_root_10_9_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.l.r T5_3.l.r suffix8140 = some suffix8169 := by decide +kernel

private theorem ok_root_10_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.l suffix7847 = some suffix8169 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.l suffix7848 = some suffix8169
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8014)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7888)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7849)
            · exact ok_root_10_9_3_b16_b0
            · exact ok_root_10_9_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_10_9_3_b16_b2
            · exact ok_root_10_9_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7853)
            · exact ok_root_10_9_3_b16_b4
            · exact ok_root_10_9_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7887)
            · exact ok_root_10_9_3_b16_b6
            · exact ok_root_10_9_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
            · exact ok_root_10_9_3_b16_b8
            · exact ok_root_10_9_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
            · exact ok_root_10_9_3_b16_b10
            · exact ok_root_10_9_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_10_9_3_b16_b12
            · exact ok_root_10_9_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
            · exact ok_root_10_9_3_b16_b14
            · exact ok_root_10_9_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8015)
            · exact ok_root_10_9_3_b16_b16
            · exact ok_root_10_9_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_10_9_3_b16_b18
            · exact ok_root_10_9_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8019)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_10_9_3_b16_b20
            · exact ok_root_10_9_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8046)
            · exact ok_root_10_9_3_b16_b22
            · exact ok_root_10_9_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
            · exact ok_root_10_9_3_b16_b24
            · exact ok_root_10_9_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_10_9_3_b16_b26
            · exact ok_root_10_9_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
            · exact ok_root_10_9_3_b16_b28
            · exact ok_root_10_9_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
            · exact ok_root_10_9_3_b16_b30
            · exact ok_root_10_9_3_b16_b31

private theorem ok_root_10_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_9.l T5_3.r suffix8169 = some suffix8174 := by decide +kernel

private theorem ok_root_10_9_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix8175 = some suffix8176 := by decide +kernel

private theorem ok_root_10_9_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix8176 = some suffix8177 := by decide +kernel

private theorem ok_root_10_9_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix8177 = some suffix8178 := by decide +kernel

private theorem ok_root_10_9_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix8178 = some suffix8179 := by decide +kernel

private theorem ok_root_10_9_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix8179 = some suffix8212 := by decide +kernel

private theorem ok_root_10_9_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix8212 = some suffix8213 := by decide +kernel

private theorem ok_root_10_9_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix8213 = some suffix8246 := by decide +kernel

private theorem ok_root_10_9_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix8246 = some suffix8247 := by decide +kernel

private theorem ok_root_10_9_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix8247 = some suffix8280 := by decide +kernel

private theorem ok_root_10_9_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix8280 = some suffix8310 := by decide +kernel

private theorem ok_root_10_9_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix8310 = some suffix8343 := by decide +kernel

private theorem ok_root_10_9_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r suffix8343 = some suffix8371 := by decide +kernel

private theorem ok_root_10_9_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l suffix8371 = some suffix8404 := by decide +kernel

private theorem ok_root_10_9_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r suffix8404 = some suffix8437 := by decide +kernel

private theorem ok_root_10_9_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l suffix8437 = some suffix8470 := by decide +kernel

private theorem ok_root_10_9_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r suffix8470 = some suffix8503 := by decide +kernel

private theorem ok_root_10_9_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.l suffix8503 = some suffix8504 := by decide +kernel

private theorem ok_root_10_9_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.l T5_3.l.r suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_10_9_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.l suffix8505 = some suffix8506 := by decide +kernel

private theorem ok_root_10_9_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.l T4_9.r.r T5_3.l.r suffix8506 = some suffix8507 := by decide +kernel

private theorem ok_root_10_9_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.l suffix8507 = some suffix8540 := by decide +kernel

private theorem ok_root_10_9_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.l T5_3.l.r suffix8540 = some suffix8541 := by decide +kernel

private theorem ok_root_10_9_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.l suffix8541 = some suffix8573 := by decide +kernel

private theorem ok_root_10_9_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.l.r T4_9.r.r T5_3.l.r suffix8573 = some suffix8574 := by decide +kernel

private theorem ok_root_10_9_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.l suffix8574 = some suffix8607 := by decide +kernel

private theorem ok_root_10_9_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.l T5_3.l.r suffix8607 = some suffix8608 := by decide +kernel

private theorem ok_root_10_9_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.l suffix8608 = some suffix8641 := by decide +kernel

private theorem ok_root_10_9_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.l T4_9.r.r T5_3.l.r suffix8641 = some suffix8642 := by decide +kernel

private theorem ok_root_10_9_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.l suffix8642 = some suffix8675 := by decide +kernel

private theorem ok_root_10_9_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.l T5_3.l.r suffix8675 = some suffix8708 := by decide +kernel

private theorem ok_root_10_9_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.l suffix8708 = some suffix8741 := by decide +kernel

private theorem ok_root_10_9_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.l.r T4_9.r.r T5_3.l.r suffix8741 = some suffix8774 := by decide +kernel

private theorem ok_root_10_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_3.l suffix8174 = some suffix8774 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.l T4_9.r T5_3.l suffix8175 = some suffix8774
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8176)
            · exact ok_root_10_9_3_b18_b0
            · exact ok_root_10_9_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
            · exact ok_root_10_9_3_b18_b2
            · exact ok_root_10_9_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
            · exact ok_root_10_9_3_b18_b4
            · exact ok_root_10_9_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
            · exact ok_root_10_9_3_b18_b6
            · exact ok_root_10_9_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8280)
            · exact ok_root_10_9_3_b18_b8
            · exact ok_root_10_9_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_10_9_3_b18_b10
            · exact ok_root_10_9_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
            · exact ok_root_10_9_3_b18_b12
            · exact ok_root_10_9_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8470)
            · exact ok_root_10_9_3_b18_b14
            · exact ok_root_10_9_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_10_9_3_b18_b16
            · exact ok_root_10_9_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_10_9_3_b18_b18
            · exact ok_root_10_9_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_10_9_3_b18_b20
            · exact ok_root_10_9_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
            · exact ok_root_10_9_3_b18_b22
            · exact ok_root_10_9_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
            · exact ok_root_10_9_3_b18_b24
            · exact ok_root_10_9_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8641)
            · exact ok_root_10_9_3_b18_b26
            · exact ok_root_10_9_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_10_9_3_b18_b28
            · exact ok_root_10_9_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8741)
            · exact ok_root_10_9_3_b18_b30
            · exact ok_root_10_9_3_b18_b31

private theorem ok_root_10_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_9.r T5_3.r suffix8774 = some suffix8783 := by decide +kernel

private theorem ok_root_10_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_9.l T5_3.l suffix8783 = some suffix8941 := by decide +kernel

private theorem ok_root_10_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_9.l T5_3.r suffix8941 = some suffix8942 := by decide +kernel

private theorem ok_root_10_9_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.l T5_3.l.l suffix8943 = some suffix8974 := by decide +kernel

private theorem ok_root_10_9_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.l T5_3.l.r suffix8974 = some suffix8975 := by decide +kernel

private theorem ok_root_10_9_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.r T5_3.l.l suffix8975 = some suffix9005 := by decide +kernel

private theorem ok_root_10_9_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.r.l T4_9.r.r T5_3.l.r suffix9005 = some suffix9006 := by decide +kernel

private theorem ok_root_10_9_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.l T5_3.l.l suffix9006 = some suffix9007 := by decide +kernel

private theorem ok_root_10_9_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.l T5_3.l.r suffix9007 = some suffix9007 := by decide +kernel

private theorem ok_root_10_9_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.r T5_3.l.l suffix9007 = some suffix9008 := by decide +kernel

private theorem ok_root_10_9_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.l T3_10.r.r T4_9.r.r T5_3.l.r suffix9008 = some suffix9008 := by decide +kernel

private theorem ok_root_10_9_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.l T5_3.l.l suffix9008 = some suffix9041 := by decide +kernel

private theorem ok_root_10_9_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.l T5_3.l.r suffix9041 = some suffix9069 := by decide +kernel

private theorem ok_root_10_9_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.r T5_3.l.l suffix9069 = some suffix9102 := by decide +kernel

private theorem ok_root_10_9_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.r.l T4_9.r.r T5_3.l.r suffix9102 = some suffix9133 := by decide +kernel

private theorem ok_root_10_9_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.l T5_3.l.l suffix9133 = some suffix9134 := by decide +kernel

private theorem ok_root_10_9_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.l T5_3.l.r suffix9134 = some suffix9135 := by decide +kernel

private theorem ok_root_10_9_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.r T5_3.l.l suffix9135 = some suffix9136 := by decide +kernel

private theorem ok_root_10_9_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.l.r T3_10.r.r T4_9.r.r T5_3.l.r suffix9136 = some suffix9137 := by decide +kernel

private theorem ok_root_10_9_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.l T5_3.l.l suffix9137 = some suffix9170 := by decide +kernel

private theorem ok_root_10_9_3_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.l T5_3.l.r suffix9170 = some suffix9171 := by decide +kernel

private theorem ok_root_10_9_3_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.r T5_3.l.l suffix9171 = some suffix9202 := by decide +kernel

private theorem ok_root_10_9_3_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.r.l T4_9.r.r T5_3.l.r suffix9202 = some suffix9203 := by decide +kernel

private theorem ok_root_10_9_3_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.l T5_3.l.l suffix9203 = some suffix9204 := by decide +kernel

private theorem ok_root_10_9_3_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.l T5_3.l.r suffix9204 = some suffix9205 := by decide +kernel

private theorem ok_root_10_9_3_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.r T5_3.l.l suffix9205 = some suffix9206 := by decide +kernel

private theorem ok_root_10_9_3_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.l T3_10.r.r T4_9.r.r T5_3.l.r suffix9206 = some suffix9207 := by decide +kernel

private theorem ok_root_10_9_3_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.l T5_3.l.l suffix9207 = some suffix9240 := by decide +kernel

private theorem ok_root_10_9_3_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.l T5_3.l.r suffix9240 = some suffix9273 := by decide +kernel

private theorem ok_root_10_9_3_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.r T5_3.l.l suffix9273 = some suffix9306 := by decide +kernel

private theorem ok_root_10_9_3_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.r.l T4_9.r.r T5_3.l.r suffix9306 = some suffix9339 := by decide +kernel

private theorem ok_root_10_9_3_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.l T5_3.l.l suffix9339 = some suffix9340 := by decide +kernel

private theorem ok_root_10_9_3_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.l T5_3.l.r suffix9340 = some suffix9341 := by decide +kernel

private theorem ok_root_10_9_3_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.r T5_3.l.l suffix9341 = some suffix9342 := by decide +kernel

private theorem ok_root_10_9_3_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.l.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.l.r T3_10.r.r T4_9.r.r T5_3.l.r suffix9342 = some suffix9343 := by decide +kernel

private theorem ok_root_10_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_9.r T5_3.l suffix8942 = some suffix9343 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.l T3_10.r T4_9.r T5_3.l suffix8943 = some suffix9343
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8974)
            · exact ok_root_10_9_3_b22_b0
            · exact ok_root_10_9_3_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
            · exact ok_root_10_9_3_b22_b2
            · exact ok_root_10_9_3_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9007)
            · exact ok_root_10_9_3_b22_b4
            · exact ok_root_10_9_3_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
            · exact ok_root_10_9_3_b22_b6
            · exact ok_root_10_9_3_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9041)
            · exact ok_root_10_9_3_b22_b8
            · exact ok_root_10_9_3_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
            · exact ok_root_10_9_3_b22_b10
            · exact ok_root_10_9_3_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
            · exact ok_root_10_9_3_b22_b12
            · exact ok_root_10_9_3_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9136)
            · exact ok_root_10_9_3_b22_b14
            · exact ok_root_10_9_3_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
            · exact ok_root_10_9_3_b22_b16
            · exact ok_root_10_9_3_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9202)
            · exact ok_root_10_9_3_b22_b18
            · exact ok_root_10_9_3_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9204)
            · exact ok_root_10_9_3_b22_b20
            · exact ok_root_10_9_3_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9206)
            · exact ok_root_10_9_3_b22_b22
            · exact ok_root_10_9_3_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9240)
            · exact ok_root_10_9_3_b22_b24
            · exact ok_root_10_9_3_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9306)
            · exact ok_root_10_9_3_b22_b26
            · exact ok_root_10_9_3_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9340)
            · exact ok_root_10_9_3_b22_b28
            · exact ok_root_10_9_3_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
            · exact ok_root_10_9_3_b22_b30
            · exact ok_root_10_9_3_b22_b31

private theorem ok_root_10_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_9.r T5_3.r suffix9343 = some suffix9350 := by decide +kernel

private theorem ok_root_10_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.l T4_9.l T5_3.l suffix9350 = some suffix9589 := by decide +kernel

private theorem ok_root_10_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.l T4_9.l T5_3.r suffix9589 = some suffix9595 := by decide +kernel

private theorem ok_root_10_9_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix9596 = some suffix9629 := by decide +kernel

private theorem ok_root_10_9_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix9629 = some suffix9659 := by decide +kernel

private theorem ok_root_10_9_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix9659 = some suffix9692 := by decide +kernel

private theorem ok_root_10_9_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix9692 = some suffix9725 := by decide +kernel

private theorem ok_root_10_9_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix9725 = some suffix9758 := by decide +kernel

private theorem ok_root_10_9_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix9758 = some suffix9791 := by decide +kernel

private theorem ok_root_10_9_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix9791 = some suffix9824 := by decide +kernel

private theorem ok_root_10_9_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix9824 = some suffix9857 := by decide +kernel

private theorem ok_root_10_9_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix9857 = some suffix9874 := by decide +kernel

private theorem ok_root_10_9_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix9874 = some suffix9882 := by decide +kernel

private theorem ok_root_10_9_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix9882 = some suffix9908 := by decide +kernel

private theorem ok_root_10_9_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix9908 = some suffix9935 := by decide +kernel

private theorem ok_root_10_9_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix9935 = some suffix9964 := by decide +kernel

private theorem ok_root_10_9_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix9964 = some suffix9990 := by decide +kernel

private theorem ok_root_10_9_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix9990 = some suffix10023 := by decide +kernel

private theorem ok_root_10_9_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix10023 = some suffix10056 := by decide +kernel

private theorem ok_root_10_9_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.l suffix10056 = some suffix10089 := by decide +kernel

private theorem ok_root_10_9_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.l T5_3.l.r suffix10089 = some suffix10122 := by decide +kernel

private theorem ok_root_10_9_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.l suffix10122 = some suffix10155 := by decide +kernel

private theorem ok_root_10_9_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_9.r.r T5_3.l.r suffix10155 = some suffix10188 := by decide +kernel

private theorem ok_root_10_9_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.l suffix10188 = some suffix10221 := by decide +kernel

private theorem ok_root_10_9_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.l T5_3.l.r suffix10221 = some suffix10254 := by decide +kernel

private theorem ok_root_10_9_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.l suffix10254 = some suffix10287 := by decide +kernel

private theorem ok_root_10_9_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_9.r.r T5_3.l.r suffix10287 = some suffix10320 := by decide +kernel

private theorem ok_root_10_9_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.l suffix10320 = some suffix10341 := by decide +kernel

private theorem ok_root_10_9_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.l T5_3.l.r suffix10341 = some suffix10360 := by decide +kernel

private theorem ok_root_10_9_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.l suffix10360 = some suffix10361 := by decide +kernel

private theorem ok_root_10_9_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_9.r.r T5_3.l.r suffix10361 = some suffix10389 := by decide +kernel

private theorem ok_root_10_9_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.l suffix10389 = some suffix10422 := by decide +kernel

private theorem ok_root_10_9_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.l T5_3.l.r suffix10422 = some suffix10455 := by decide +kernel

private theorem ok_root_10_9_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.l suffix10455 = some suffix10488 := by decide +kernel

private theorem ok_root_10_9_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_9.r.r T5_3.l.r suffix10488 = some suffix10521 := by decide +kernel

private theorem ok_root_10_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.l T4_9.r T5_3.l suffix9595 = some suffix10521 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.r T3_10.l T4_9.r T5_3.l suffix9596 = some suffix10521
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10056)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
            · exact ok_root_10_9_3_b26_b0
            · exact ok_root_10_9_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9692)
            · exact ok_root_10_9_3_b26_b2
            · exact ok_root_10_9_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9758)
            · exact ok_root_10_9_3_b26_b4
            · exact ok_root_10_9_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9824)
            · exact ok_root_10_9_3_b26_b6
            · exact ok_root_10_9_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9874)
            · exact ok_root_10_9_3_b26_b8
            · exact ok_root_10_9_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9908)
            · exact ok_root_10_9_3_b26_b10
            · exact ok_root_10_9_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9964)
            · exact ok_root_10_9_3_b26_b12
            · exact ok_root_10_9_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10023)
            · exact ok_root_10_9_3_b26_b14
            · exact ok_root_10_9_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10320)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
            · exact ok_root_10_9_3_b26_b16
            · exact ok_root_10_9_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10155)
            · exact ok_root_10_9_3_b26_b18
            · exact ok_root_10_9_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10221)
            · exact ok_root_10_9_3_b26_b20
            · exact ok_root_10_9_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10287)
            · exact ok_root_10_9_3_b26_b22
            · exact ok_root_10_9_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_10_9_3_b26_b24
            · exact ok_root_10_9_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
            · exact ok_root_10_9_3_b26_b26
            · exact ok_root_10_9_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_10_9_3_b26_b28
            · exact ok_root_10_9_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
            · exact ok_root_10_9_3_b26_b30
            · exact ok_root_10_9_3_b26_b31

private theorem ok_root_10_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.l T4_9.r T5_3.r suffix10521 = some suffix10754 := by decide +kernel

private theorem ok_root_10_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_9.l T5_3.l suffix10754 = some suffix10887 := by decide +kernel

private theorem ok_root_10_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_9.l T5_3.r suffix10887 = some suffix10890 := by decide +kernel

private theorem ok_root_10_9_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.l suffix10891 = some suffix10924 := by decide +kernel

private theorem ok_root_10_9_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.r suffix10924 = some suffix10954 := by decide +kernel

private theorem ok_root_10_9_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.l suffix10954 = some suffix10987 := by decide +kernel

private theorem ok_root_10_9_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.r suffix10987 = some suffix11020 := by decide +kernel

private theorem ok_root_10_9_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.l suffix11020 = some suffix11021 := by decide +kernel

private theorem ok_root_10_9_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.r suffix11021 = some suffix11022 := by decide +kernel

private theorem ok_root_10_9_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.l suffix11022 = some suffix11023 := by decide +kernel

private theorem ok_root_10_9_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.r suffix11023 = some suffix11024 := by decide +kernel

private theorem ok_root_10_9_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.l suffix11024 = some suffix11050 := by decide +kernel

private theorem ok_root_10_9_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.r suffix11050 = some suffix11067 := by decide +kernel

private theorem ok_root_10_9_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.l suffix11067 = some suffix11100 := by decide +kernel

private theorem ok_root_10_9_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.r suffix11100 = some suffix11130 := by decide +kernel

private theorem ok_root_10_9_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.l suffix11130 = some suffix11131 := by decide +kernel

private theorem ok_root_10_9_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.r suffix11131 = some suffix11132 := by decide +kernel

private theorem ok_root_10_9_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.l suffix11132 = some suffix11133 := by decide +kernel

private theorem ok_root_10_9_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.r suffix11133 = some suffix11134 := by decide +kernel

private theorem ok_root_10_9_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.l suffix11134 = some suffix11167 := by decide +kernel

private theorem ok_root_10_9_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_9.r.l T5_3.l.r suffix11167 = some suffix11200 := by decide +kernel

private theorem ok_root_10_9_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.l suffix11200 = some suffix11233 := by decide +kernel

private theorem ok_root_10_9_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_9.r.r T5_3.l.r suffix11233 = some suffix11266 := by decide +kernel

private theorem ok_root_10_9_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.l suffix11266 = some suffix11267 := by decide +kernel

private theorem ok_root_10_9_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_9.r.l T5_3.l.r suffix11267 = some suffix11268 := by decide +kernel

private theorem ok_root_10_9_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.l suffix11268 = some suffix11269 := by decide +kernel

private theorem ok_root_10_9_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_9.r.r T5_3.l.r suffix11269 = some suffix11270 := by decide +kernel

private theorem ok_root_10_9_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.l suffix11270 = some suffix11303 := by decide +kernel

private theorem ok_root_10_9_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_9.r.l T5_3.l.r suffix11303 = some suffix11335 := by decide +kernel

private theorem ok_root_10_9_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.l suffix11335 = some suffix11368 := by decide +kernel

private theorem ok_root_10_9_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_9.r.r T5_3.l.r suffix11368 = some suffix11401 := by decide +kernel

private theorem ok_root_10_9_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.l suffix11401 = some suffix11402 := by decide +kernel

private theorem ok_root_10_9_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_9.r.l T5_3.l.r suffix11402 = some suffix11403 := by decide +kernel

private theorem ok_root_10_9_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.l suffix11403 = some suffix11404 := by decide +kernel

private theorem ok_root_10_9_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_9.r.r T5_3.l.r suffix11404 = some suffix11405 := by decide +kernel

private theorem ok_root_10_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_9.r T5_3.l suffix10890 = some suffix11405 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.r T3_10.r T4_9.r T5_3.l suffix10891 = some suffix11405
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11024)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
            · exact ok_root_10_9_3_b30_b0
            · exact ok_root_10_9_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10987)
            · exact ok_root_10_9_3_b30_b2
            · exact ok_root_10_9_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
            · exact ok_root_10_9_3_b30_b4
            · exact ok_root_10_9_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11023)
            · exact ok_root_10_9_3_b30_b6
            · exact ok_root_10_9_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
            · exact ok_root_10_9_3_b30_b8
            · exact ok_root_10_9_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11100)
            · exact ok_root_10_9_3_b30_b10
            · exact ok_root_10_9_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_10_9_3_b30_b12
            · exact ok_root_10_9_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11133)
            · exact ok_root_10_9_3_b30_b14
            · exact ok_root_10_9_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
            · exact ok_root_10_9_3_b30_b16
            · exact ok_root_10_9_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11233)
            · exact ok_root_10_9_3_b30_b18
            · exact ok_root_10_9_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11267)
            · exact ok_root_10_9_3_b30_b20
            · exact ok_root_10_9_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11269)
            · exact ok_root_10_9_3_b30_b22
            · exact ok_root_10_9_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11303)
            · exact ok_root_10_9_3_b30_b24
            · exact ok_root_10_9_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11368)
            · exact ok_root_10_9_3_b30_b26
            · exact ok_root_10_9_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11402)
            · exact ok_root_10_9_3_b30_b28
            · exact ok_root_10_9_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11404)
            · exact ok_root_10_9_3_b30_b30
            · exact ok_root_10_9_3_b30_b31

private theorem ok_root_10_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_9.r T5_3.r suffix11405 = some suffix11542 := by decide +kernel

private theorem ok_root_10_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_3.v) T1_0 T2_7 T3_10 T4_9 T5_3 suffix6779 = some suffix11542 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_9 T5_3 suffix6780 = some suffix11542
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6896)
            · exact ok_root_10_9_3_b0
            · exact ok_root_10_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_10_9_3_b2
            · exact ok_root_10_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
            · exact ok_root_10_9_3_b4
            · exact ok_root_10_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
            · exact ok_root_10_9_3_b6
            · exact ok_root_10_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
            · exact ok_root_10_9_3_b8
            · exact ok_root_10_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7699)
            · exact ok_root_10_9_3_b10
            · exact ok_root_10_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
            · exact ok_root_10_9_3_b12
            · exact ok_root_10_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
            · exact ok_root_10_9_3_b14
            · exact ok_root_10_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
            · exact ok_root_10_9_3_b16
            · exact ok_root_10_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8774)
            · exact ok_root_10_9_3_b18
            · exact ok_root_10_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
            · exact ok_root_10_9_3_b20
            · exact ok_root_10_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9343)
            · exact ok_root_10_9_3_b22
            · exact ok_root_10_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
            · exact ok_root_10_9_3_b24
            · exact ok_root_10_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
            · exact ok_root_10_9_3_b26
            · exact ok_root_10_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10887)
            · exact ok_root_10_9_3_b28
            · exact ok_root_10_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
            · exact ok_root_10_9_3_b30
            · exact ok_root_10_9_3_b31

private theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix11542 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_5 : run_root_10_9 T5_5 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix891 = some suffix11545 := by
  have h12 : allH [] run_root_10_9 suffix11545 = some suffix11545 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

private noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add v.v) T1_0 T2_7 T3_10 T4_10 v

private theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix11545 = some suffix11545 := by decide +kernel

private theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix11545 = some suffix11546 := by decide +kernel

private theorem ok_root_10_10_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.l suffix11547 = some suffix11554 := by decide +kernel

private theorem ok_root_10_10_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_2.r suffix11554 = some suffix11681 := by decide +kernel

private theorem ok_root_10_10_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.l suffix11681 = some suffix11681 := by decide +kernel

private theorem ok_root_10_10_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_2.r suffix11681 = some suffix11682 := by decide +kernel

private theorem ok_root_10_10_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.l suffix11682 = some suffix11686 := by decide +kernel

private theorem ok_root_10_10_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_2.r suffix11686 = some suffix11757 := by decide +kernel

private theorem ok_root_10_10_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.l suffix11757 = some suffix11757 := by decide +kernel

private theorem ok_root_10_10_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_2.r suffix11757 = some suffix11758 := by decide +kernel

private theorem ok_root_10_10_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.l suffix11758 = some suffix11759 := by decide +kernel

private theorem ok_root_10_10_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_2.r suffix11759 = some suffix11806 := by decide +kernel

private theorem ok_root_10_10_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.l suffix11806 = some suffix11806 := by decide +kernel

private theorem ok_root_10_10_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_2.r suffix11806 = some suffix11807 := by decide +kernel

private theorem ok_root_10_10_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.l suffix11807 = some suffix11808 := by decide +kernel

private theorem ok_root_10_10_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_2.r suffix11808 = some suffix11845 := by decide +kernel

private theorem ok_root_10_10_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.l suffix11845 = some suffix11845 := by decide +kernel

private theorem ok_root_10_10_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_2.r suffix11845 = some suffix11846 := by decide +kernel

private theorem ok_root_10_10_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.l suffix11846 = some suffix11849 := by decide +kernel

private theorem ok_root_10_10_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_2.r suffix11849 = some suffix12054 := by decide +kernel

private theorem ok_root_10_10_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.l suffix12054 = some suffix12054 := by decide +kernel

private theorem ok_root_10_10_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_2.r suffix12054 = some suffix12055 := by decide +kernel

private theorem ok_root_10_10_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.l suffix12055 = some suffix12056 := by decide +kernel

private theorem ok_root_10_10_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_2.r suffix12056 = some suffix12197 := by decide +kernel

private theorem ok_root_10_10_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.l suffix12197 = some suffix12197 := by decide +kernel

private theorem ok_root_10_10_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_2.r suffix12197 = some suffix12198 := by decide +kernel

private theorem ok_root_10_10_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.l suffix12198 = some suffix12198 := by decide +kernel

private theorem ok_root_10_10_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_2.r suffix12198 = some suffix12298 := by decide +kernel

private theorem ok_root_10_10_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.l suffix12298 = some suffix12298 := by decide +kernel

private theorem ok_root_10_10_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_2.r suffix12298 = some suffix12299 := by decide +kernel

private theorem ok_root_10_10_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.l suffix12299 = some suffix12300 := by decide +kernel

private theorem ok_root_10_10_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_2.r suffix12300 = some suffix12385 := by decide +kernel

private theorem ok_root_10_10_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.l suffix12385 = some suffix12385 := by decide +kernel

private theorem ok_root_10_10_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_2.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_2.r suffix12385 = some suffix12386 := by decide +kernel

private theorem ok_root_10_10_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_2.v) T1_0 T2_7 T3_10 T4_10 T5_2 suffix11546 = some suffix12386 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_10 T5_2 suffix11547 = some suffix12386
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11846)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11758)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_10_10_2_b0
            · exact ok_root_10_10_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
            · exact ok_root_10_10_2_b2
            · exact ok_root_10_10_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11686)
            · exact ok_root_10_10_2_b4
            · exact ok_root_10_10_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
            · exact ok_root_10_10_2_b6
            · exact ok_root_10_10_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11759)
            · exact ok_root_10_10_2_b8
            · exact ok_root_10_10_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
            · exact ok_root_10_10_2_b10
            · exact ok_root_10_10_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11808)
            · exact ok_root_10_10_2_b12
            · exact ok_root_10_10_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11845)
            · exact ok_root_10_10_2_b14
            · exact ok_root_10_10_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11849)
            · exact ok_root_10_10_2_b16
            · exact ok_root_10_10_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12054)
            · exact ok_root_10_10_2_b18
            · exact ok_root_10_10_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12056)
            · exact ok_root_10_10_2_b20
            · exact ok_root_10_10_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
            · exact ok_root_10_10_2_b22
            · exact ok_root_10_10_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_10_10_2_b24
            · exact ok_root_10_10_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12298)
            · exact ok_root_10_10_2_b26
            · exact ok_root_10_10_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12300)
            · exact ok_root_10_10_2_b28
            · exact ok_root_10_10_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12385)
            · exact ok_root_10_10_2_b30
            · exact ok_root_10_10_2_b31

private theorem ok_root_10_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.l suffix12387 = some suffix12430 := by decide +kernel

private theorem ok_root_10_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.l T5_3.r suffix12430 = some suffix12431 := by decide +kernel

private theorem ok_root_10_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.l suffix12431 = some suffix12432 := by decide +kernel

private theorem ok_root_10_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.l T4_10.r T5_3.r suffix12432 = some suffix12432 := by decide +kernel

private theorem ok_root_10_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.l suffix12432 = some suffix12466 := by decide +kernel

private theorem ok_root_10_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.l T5_3.r suffix12466 = some suffix12466 := by decide +kernel

private theorem ok_root_10_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.l suffix12466 = some suffix12467 := by decide +kernel

private theorem ok_root_10_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.l T3_10.r T4_10.r T5_3.r suffix12467 = some suffix12467 := by decide +kernel

private theorem ok_root_10_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.l suffix12467 = some suffix12594 := by decide +kernel

private theorem ok_root_10_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.l T5_3.r suffix12594 = some suffix12600 := by decide +kernel

private theorem ok_root_10_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.l suffix12600 = some suffix12601 := by decide +kernel

private theorem ok_root_10_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.l T4_10.r T5_3.r suffix12601 = some suffix12602 := by decide +kernel

private theorem ok_root_10_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.l suffix12602 = some suffix12694 := by decide +kernel

private theorem ok_root_10_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.l T5_3.r suffix12694 = some suffix12698 := by decide +kernel

private theorem ok_root_10_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.l suffix12698 = some suffix12699 := by decide +kernel

private theorem ok_root_10_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.l T2_7.r T3_10.r T4_10.r T5_3.r suffix12699 = some suffix12700 := by decide +kernel

private theorem ok_root_10_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.l suffix12700 = some suffix12913 := by decide +kernel

private theorem ok_root_10_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.l T5_3.r suffix12913 = some suffix12916 := by decide +kernel

private theorem ok_root_10_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.l suffix12916 = some suffix12917 := by decide +kernel

private theorem ok_root_10_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.l T4_10.r T5_3.r suffix12917 = some suffix12917 := by decide +kernel

private theorem ok_root_10_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.l suffix12917 = some suffix13074 := by decide +kernel

private theorem ok_root_10_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.l T5_3.r suffix13074 = some suffix13078 := by decide +kernel

private theorem ok_root_10_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.l suffix13078 = some suffix13079 := by decide +kernel

private theorem ok_root_10_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.l T3_10.r T4_10.r T5_3.r suffix13079 = some suffix13079 := by decide +kernel

private theorem ok_root_10_10_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.l suffix13080 = some suffix13113 := by decide +kernel

private theorem ok_root_10_10_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.r suffix13113 = some suffix13139 := by decide +kernel

private theorem ok_root_10_10_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.l suffix13139 = some suffix13140 := by decide +kernel

private theorem ok_root_10_10_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.r suffix13140 = some suffix13141 := by decide +kernel

private theorem ok_root_10_10_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_10.l.l T5_3.l.l suffix13141 = some suffix13174 := by decide +kernel

private theorem ok_root_10_10_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_10.l.l T5_3.l.r suffix13174 = some suffix13207 := by decide +kernel

private theorem ok_root_10_10_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_10.l.r T5_3.l.l suffix13207 = some suffix13208 := by decide +kernel

private theorem ok_root_10_10_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.l.r T4_10.l.r T5_3.l.r suffix13208 = some suffix13224 := by decide +kernel

private theorem ok_root_10_10_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_10.l.l T5_3.l.l suffix13224 = some suffix13225 := by decide +kernel

private theorem ok_root_10_10_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_10.l.l T5_3.l.r suffix13225 = some suffix13246 := by decide +kernel

private theorem ok_root_10_10_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_10.l.r T5_3.l.l suffix13246 = some suffix13247 := by decide +kernel

private theorem ok_root_10_10_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.l T4_10.l.r T5_3.l.r suffix13247 = some suffix13248 := by decide +kernel

private theorem ok_root_10_10_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_10.l.l T5_3.l.l suffix13248 = some suffix13281 := by decide +kernel

private theorem ok_root_10_10_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_10.l.l T5_3.l.r suffix13281 = some suffix13314 := by decide +kernel

private theorem ok_root_10_10_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_10.l.r T5_3.l.l suffix13314 = some suffix13315 := by decide +kernel

private theorem ok_root_10_10_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.l.r T4_10.l.r T5_3.l.r suffix13315 = some suffix13316 := by decide +kernel

private theorem ok_root_10_10_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.l suffix13316 = some suffix13342 := by decide +kernel

private theorem ok_root_10_10_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_10.l.l T5_3.l.r suffix13342 = some suffix13366 := by decide +kernel

private theorem ok_root_10_10_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.l suffix13366 = some suffix13367 := by decide +kernel

private theorem ok_root_10_10_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.l T4_10.l.r T5_3.l.r suffix13367 = some suffix13368 := by decide +kernel

private theorem ok_root_10_10_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_10.l.l T5_3.l.l suffix13368 = some suffix13401 := by decide +kernel

private theorem ok_root_10_10_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_10.l.l T5_3.l.r suffix13401 = some suffix13434 := by decide +kernel

private theorem ok_root_10_10_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_10.l.r T5_3.l.l suffix13434 = some suffix13455 := by decide +kernel

private theorem ok_root_10_10_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.l.r T4_10.l.r T5_3.l.r suffix13455 = some suffix13470 := by decide +kernel

private theorem ok_root_10_10_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_10.l.l T5_3.l.l suffix13470 = some suffix13471 := by decide +kernel

private theorem ok_root_10_10_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_10.l.l T5_3.l.r suffix13471 = some suffix13492 := by decide +kernel

private theorem ok_root_10_10_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_10.l.r T5_3.l.l suffix13492 = some suffix13493 := by decide +kernel

private theorem ok_root_10_10_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.l T4_10.l.r T5_3.l.r suffix13493 = some suffix13494 := by decide +kernel

private theorem ok_root_10_10_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_10.l.l T5_3.l.l suffix13494 = some suffix13525 := by decide +kernel

private theorem ok_root_10_10_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_10.l.l T5_3.l.r suffix13525 = some suffix13558 := by decide +kernel

private theorem ok_root_10_10_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_10.l.r T5_3.l.l suffix13558 = some suffix13559 := by decide +kernel

private theorem ok_root_10_10_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.l.r T4_10.l.r T5_3.l.r suffix13559 = some suffix13584 := by decide +kernel

private theorem ok_root_10_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_3.l suffix13079 = some suffix13584 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.r T3_10.l T4_10.l T5_3.l suffix13080 = some suffix13584
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13316)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13113)
            · exact ok_root_10_10_3_b24_b0
            · exact ok_root_10_10_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13140)
            · exact ok_root_10_10_3_b24_b2
            · exact ok_root_10_10_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13174)
            · exact ok_root_10_10_3_b24_b4
            · exact ok_root_10_10_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13208)
            · exact ok_root_10_10_3_b24_b6
            · exact ok_root_10_10_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13225)
            · exact ok_root_10_10_3_b24_b8
            · exact ok_root_10_10_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13247)
            · exact ok_root_10_10_3_b24_b10
            · exact ok_root_10_10_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13281)
            · exact ok_root_10_10_3_b24_b12
            · exact ok_root_10_10_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13315)
            · exact ok_root_10_10_3_b24_b14
            · exact ok_root_10_10_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13470)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13342)
            · exact ok_root_10_10_3_b24_b16
            · exact ok_root_10_10_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13367)
            · exact ok_root_10_10_3_b24_b18
            · exact ok_root_10_10_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13401)
            · exact ok_root_10_10_3_b24_b20
            · exact ok_root_10_10_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13455)
            · exact ok_root_10_10_3_b24_b22
            · exact ok_root_10_10_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
            · exact ok_root_10_10_3_b24_b24
            · exact ok_root_10_10_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13493)
            · exact ok_root_10_10_3_b24_b26
            · exact ok_root_10_10_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13525)
            · exact ok_root_10_10_3_b24_b28
            · exact ok_root_10_10_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13559)
            · exact ok_root_10_10_3_b24_b30
            · exact ok_root_10_10_3_b24_b31

private theorem ok_root_10_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.l T4_10.l T5_3.r suffix13584 = some suffix13693 := by decide +kernel

private theorem ok_root_10_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_3.l suffix13693 = some suffix13698 := by decide +kernel

private theorem ok_root_10_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.l T4_10.r T5_3.r suffix13698 = some suffix13700 := by decide +kernel

private theorem ok_root_10_10_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix13701 = some suffix13734 := by decide +kernel

private theorem ok_root_10_10_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix13734 = some suffix13767 := by decide +kernel

private theorem ok_root_10_10_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix13767 = some suffix13768 := by decide +kernel

private theorem ok_root_10_10_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix13768 = some suffix13790 := by decide +kernel

private theorem ok_root_10_10_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix13790 = some suffix13791 := by decide +kernel

private theorem ok_root_10_10_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix13791 = some suffix13792 := by decide +kernel

private theorem ok_root_10_10_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix13792 = some suffix13793 := by decide +kernel

private theorem ok_root_10_10_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix13793 = some suffix13794 := by decide +kernel

private theorem ok_root_10_10_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix13794 = some suffix13826 := by decide +kernel

private theorem ok_root_10_10_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix13826 = some suffix13859 := by decide +kernel

private theorem ok_root_10_10_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix13859 = some suffix13882 := by decide +kernel

private theorem ok_root_10_10_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix13882 = some suffix13883 := by decide +kernel

private theorem ok_root_10_10_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix13883 = some suffix13884 := by decide +kernel

private theorem ok_root_10_10_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix13884 = some suffix13885 := by decide +kernel

private theorem ok_root_10_10_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix13885 = some suffix13886 := by decide +kernel

private theorem ok_root_10_10_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix13886 = some suffix13887 := by decide +kernel

private theorem ok_root_10_10_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix13887 = some suffix13920 := by decide +kernel

private theorem ok_root_10_10_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix13920 = some suffix13953 := by decide +kernel

private theorem ok_root_10_10_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix13953 = some suffix13983 := by decide +kernel

private theorem ok_root_10_10_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix13983 = some suffix14010 := by decide +kernel

private theorem ok_root_10_10_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix14010 = some suffix14011 := by decide +kernel

private theorem ok_root_10_10_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix14011 = some suffix14012 := by decide +kernel

private theorem ok_root_10_10_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix14012 = some suffix14013 := by decide +kernel

private theorem ok_root_10_10_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix14013 = some suffix14014 := by decide +kernel

private theorem ok_root_10_10_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix14014 = some suffix14047 := by decide +kernel

private theorem ok_root_10_10_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix14047 = some suffix14080 := by decide +kernel

private theorem ok_root_10_10_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix14080 = some suffix14081 := by decide +kernel

private theorem ok_root_10_10_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix14081 = some suffix14082 := by decide +kernel

private theorem ok_root_10_10_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix14082 = some suffix14083 := by decide +kernel

private theorem ok_root_10_10_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix14083 = some suffix14084 := by decide +kernel

private theorem ok_root_10_10_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix14084 = some suffix14085 := by decide +kernel

private theorem ok_root_10_10_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_0.r.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix14085 = some suffix14086 := by decide +kernel

private theorem ok_root_10_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_3.l suffix13700 = some suffix14086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_7.r T3_10.r T4_10.l T5_3.l suffix13701 = some suffix14086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13887)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13794)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13734)
            · exact ok_root_10_10_3_b28_b0
            · exact ok_root_10_10_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13768)
            · exact ok_root_10_10_3_b28_b2
            · exact ok_root_10_10_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13791)
            · exact ok_root_10_10_3_b28_b4
            · exact ok_root_10_10_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13793)
            · exact ok_root_10_10_3_b28_b6
            · exact ok_root_10_10_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13826)
            · exact ok_root_10_10_3_b28_b8
            · exact ok_root_10_10_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13882)
            · exact ok_root_10_10_3_b28_b10
            · exact ok_root_10_10_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13884)
            · exact ok_root_10_10_3_b28_b12
            · exact ok_root_10_10_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13886)
            · exact ok_root_10_10_3_b28_b14
            · exact ok_root_10_10_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13920)
            · exact ok_root_10_10_3_b28_b16
            · exact ok_root_10_10_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13983)
            · exact ok_root_10_10_3_b28_b18
            · exact ok_root_10_10_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14011)
            · exact ok_root_10_10_3_b28_b20
            · exact ok_root_10_10_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14013)
            · exact ok_root_10_10_3_b28_b22
            · exact ok_root_10_10_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14047)
            · exact ok_root_10_10_3_b28_b24
            · exact ok_root_10_10_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14081)
            · exact ok_root_10_10_3_b28_b26
            · exact ok_root_10_10_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14083)
            · exact ok_root_10_10_3_b28_b28
            · exact ok_root_10_10_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14085)
            · exact ok_root_10_10_3_b28_b30
            · exact ok_root_10_10_3_b28_b31

private theorem ok_root_10_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.l T5_3.r suffix14086 = some suffix14207 := by decide +kernel

private theorem ok_root_10_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.l suffix14207 = some suffix14208 := by decide +kernel

private theorem ok_root_10_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_7.r.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_0.r T2_7.r T3_10.r T4_10.r T5_3.r suffix14208 = some suffix14212 := by decide +kernel

private theorem ok_root_10_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_7.v).add T3_10.v).add T4_10.v).add T5_3.v) T1_0 T2_7 T3_10 T4_10 T5_3 suffix12386 = some suffix14212 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_7 T3_10 T4_10 T5_3 suffix12387 = some suffix14212
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12700)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
            · exact ok_root_10_10_3_b0
            · exact ok_root_10_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_10_10_3_b2
            · exact ok_root_10_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
            · exact ok_root_10_10_3_b4
            · exact ok_root_10_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_10_10_3_b6
            · exact ok_root_10_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12594)
            · exact ok_root_10_10_3_b8
            · exact ok_root_10_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12601)
            · exact ok_root_10_10_3_b10
            · exact ok_root_10_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
            · exact ok_root_10_10_3_b12
            · exact ok_root_10_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12699)
            · exact ok_root_10_10_3_b14
            · exact ok_root_10_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13079)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12913)
            · exact ok_root_10_10_3_b16
            · exact ok_root_10_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12917)
            · exact ok_root_10_10_3_b18
            · exact ok_root_10_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13074)
            · exact ok_root_10_10_3_b20
            · exact ok_root_10_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13079)
            · exact ok_root_10_10_3_b22
            · exact ok_root_10_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13584)
            · exact ok_root_10_10_3_b24
            · exact ok_root_10_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13698)
            · exact ok_root_10_10_3_b26
            · exact ok_root_10_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14086)
            · exact ok_root_10_10_3_b28
            · exact ok_root_10_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
            · exact ok_root_10_10_3_b30
            · exact ok_root_10_10_3_b31

private theorem ok_root_10_10_4 : run_root_10_10 T5_4 suffix14212 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_5 : run_root_10_10 T5_5 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_6 : run_root_10_10 T5_6 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_7 : run_root_10_10 T5_7 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_8 : run_root_10_10 T5_8 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix14215 = some suffix14215 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix11545 = some suffix14215 := by
  have h12 : allH [] run_root_10_10 suffix14215 = some suffix14215 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14215 = some suffix14217 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix825 = some suffix14217 := by
  have h12 : allH [] run_root_10 suffix14217 = some suffix14217 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix14217 = some suffix14266 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_7.v) T1_0 T2_7 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_7 L3 L4 L5 hs_0_7 = true := by
  rw [Replay00_07.original]
  exact Replay00_07.checked
#print axioms sub2_0_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
