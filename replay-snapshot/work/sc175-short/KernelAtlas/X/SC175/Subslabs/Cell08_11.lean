import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell08_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_11.v).add v.v) T1_8 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_7.v).add v.v) T1_8 T2_11 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix133 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix133 = some suffix135 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix135 = some suffix261 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix261 = some suffix456 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix456 = some suffix459 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix459 = some suffix462 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix462 = some suffix470 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix470 = some suffix474 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix474 = some suffix476 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix132 = some suffix476 := by
  have h12 : allH [] run_root_7 suffix476 = some suffix476 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix476 = some suffix522 := by decide +kernel

private noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_9.v).add v.v) T1_8 T2_11 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix522 = some suffix524 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix524 = some suffix525 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix525 = some suffix525 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix525 = some suffix526 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix526 = some suffix536 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix536 = some suffix769 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix769 = some suffix805 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix805 = some suffix806 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix806 = some suffix806 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix806 = some suffix808 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix808 = some suffix810 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix810 = some suffix812 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix522 = some suffix812 := by
  have h12 : allH [] run_root_9 suffix812 = some suffix812 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add v.v) T1_8 T2_11 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix812 = some suffix812 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix812 = some suffix816 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix816 = some suffix822 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix822 = some suffix884 := by decide +kernel

private noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add v.v) T1_8 T2_11 T3_10 T4_5 v

private theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix884 = some suffix884 := by decide +kernel

private theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix884 = some suffix884 := by decide +kernel

private theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix884 = some suffix884 := by decide +kernel

private theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix884 = some suffix884 := by decide +kernel

private theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix884 = some suffix884 := by decide +kernel

private theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix884 = some suffix886 := by decide +kernel

private theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.l suffix887 = some suffix981 := by decide +kernel

private theorem ok_root_10_5_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_10_5_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_10_5_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix984 = some suffix1017 := by decide +kernel

private theorem ok_root_10_5_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix1017 = some suffix1046 := by decide +kernel

private theorem ok_root_10_5_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix1046 = some suffix1047 := by decide +kernel

private theorem ok_root_10_5_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_10_5_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix1048 = some suffix1079 := by decide +kernel

private theorem ok_root_10_5_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix1079 = some suffix1100 := by decide +kernel

private theorem ok_root_10_5_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix1100 = some suffix1101 := by decide +kernel

private theorem ok_root_10_5_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix1101 = some suffix1102 := by decide +kernel

private theorem ok_root_10_5_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix1102 = some suffix1103 := by decide +kernel

private theorem ok_root_10_5_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_10_5_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_10_5_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix1105 = some suffix1106 := by decide +kernel

private theorem ok_root_10_5_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix1106 = some suffix1122 := by decide +kernel

private theorem ok_root_10_5_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix1122 = some suffix1141 := by decide +kernel

private theorem ok_root_10_5_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix1141 = some suffix1142 := by decide +kernel

private theorem ok_root_10_5_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_10_5_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix1143 = some suffix1176 := by decide +kernel

private theorem ok_root_10_5_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix1176 = some suffix1209 := by decide +kernel

private theorem ok_root_10_5_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix1209 = some suffix1239 := by decide +kernel

private theorem ok_root_10_5_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix1239 = some suffix1265 := by decide +kernel

private theorem ok_root_10_5_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix1265 = some suffix1298 := by decide +kernel

private theorem ok_root_10_5_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix1298 = some suffix1331 := by decide +kernel

private theorem ok_root_10_5_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix1331 = some suffix1332 := by decide +kernel

private theorem ok_root_10_5_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix1332 = some suffix1333 := by decide +kernel

private theorem ok_root_10_5_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix1333 = some suffix1366 := by decide +kernel

private theorem ok_root_10_5_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix1366 = some suffix1399 := by decide +kernel

private theorem ok_root_10_5_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix1399 = some suffix1410 := by decide +kernel

private theorem ok_root_10_5_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix1410 = some suffix1428 := by decide +kernel

private theorem ok_root_10_5_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix1428 = some suffix1458 := by decide +kernel

private theorem ok_root_10_5_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix1458 = some suffix1491 := by decide +kernel

private theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.r suffix981 = some suffix1491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.r suffix982 = some suffix1491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_10_5_6_b1_b0
            · exact ok_root_10_5_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_10_5_6_b1_b2
            · exact ok_root_10_5_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_10_5_6_b1_b4
            · exact ok_root_10_5_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_10_5_6_b1_b6
            · exact ok_root_10_5_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_10_5_6_b1_b8
            · exact ok_root_10_5_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_10_5_6_b1_b10
            · exact ok_root_10_5_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_10_5_6_b1_b12
            · exact ok_root_10_5_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
            · exact ok_root_10_5_6_b1_b14
            · exact ok_root_10_5_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_10_5_6_b1_b16
            · exact ok_root_10_5_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_10_5_6_b1_b18
            · exact ok_root_10_5_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
            · exact ok_root_10_5_6_b1_b20
            · exact ok_root_10_5_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_10_5_6_b1_b22
            · exact ok_root_10_5_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_10_5_6_b1_b24
            · exact ok_root_10_5_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_10_5_6_b1_b26
            · exact ok_root_10_5_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
            · exact ok_root_10_5_6_b1_b28
            · exact ok_root_10_5_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_10_5_6_b1_b30
            · exact ok_root_10_5_6_b1_b31

private theorem ok_root_10_5_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_6.l suffix1491 = some suffix1613 := by decide +kernel

private theorem ok_root_10_5_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l suffix1614 = some suffix1647 := by decide +kernel

private theorem ok_root_10_5_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r suffix1647 = some suffix1679 := by decide +kernel

private theorem ok_root_10_5_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l suffix1679 = some suffix1705 := by decide +kernel

private theorem ok_root_10_5_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r suffix1705 = some suffix1719 := by decide +kernel

private theorem ok_root_10_5_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l suffix1719 = some suffix1752 := by decide +kernel

private theorem ok_root_10_5_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r suffix1752 = some suffix1783 := by decide +kernel

private theorem ok_root_10_5_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l suffix1783 = some suffix1816 := by decide +kernel

private theorem ok_root_10_5_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r suffix1816 = some suffix1843 := by decide +kernel

private theorem ok_root_10_5_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l suffix1843 = some suffix1874 := by decide +kernel

private theorem ok_root_10_5_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r suffix1874 = some suffix1907 := by decide +kernel

private theorem ok_root_10_5_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.l suffix1907 = some suffix1908 := by decide +kernel

private theorem ok_root_10_5_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.r suffix1908 = some suffix1934 := by decide +kernel

private theorem ok_root_10_5_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.l suffix1934 = some suffix1964 := by decide +kernel

private theorem ok_root_10_5_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.r suffix1964 = some suffix1996 := by decide +kernel

private theorem ok_root_10_5_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.l suffix1996 = some suffix2026 := by decide +kernel

private theorem ok_root_10_5_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.r suffix2026 = some suffix2059 := by decide +kernel

private theorem ok_root_10_5_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l suffix2059 = some suffix2092 := by decide +kernel

private theorem ok_root_10_5_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r suffix2092 = some suffix2125 := by decide +kernel

private theorem ok_root_10_5_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l suffix2125 = some suffix2158 := by decide +kernel

private theorem ok_root_10_5_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r suffix2158 = some suffix2190 := by decide +kernel

private theorem ok_root_10_5_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l suffix2190 = some suffix2223 := by decide +kernel

private theorem ok_root_10_5_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r suffix2223 = some suffix2256 := by decide +kernel

private theorem ok_root_10_5_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l suffix2256 = some suffix2289 := by decide +kernel

private theorem ok_root_10_5_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r suffix2289 = some suffix2322 := by decide +kernel

private theorem ok_root_10_5_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l suffix2322 = some suffix2355 := by decide +kernel

private theorem ok_root_10_5_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r suffix2355 = some suffix2388 := by decide +kernel

private theorem ok_root_10_5_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.l suffix2388 = some suffix2421 := by decide +kernel

private theorem ok_root_10_5_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.r suffix2421 = some suffix2454 := by decide +kernel

private theorem ok_root_10_5_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.l suffix2454 = some suffix2487 := by decide +kernel

private theorem ok_root_10_5_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.r suffix2487 = some suffix2520 := by decide +kernel

private theorem ok_root_10_5_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.l suffix2520 = some suffix2553 := by decide +kernel

private theorem ok_root_10_5_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.r suffix2553 = some suffix2586 := by decide +kernel

private theorem ok_root_10_5_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_6.r suffix1613 = some suffix2586 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.l T4_5.r T5_6.r suffix1614 = some suffix2586
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2059)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
            · exact ok_root_10_5_6_b3_b0
            · exact ok_root_10_5_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
            · exact ok_root_10_5_6_b3_b2
            · exact ok_root_10_5_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_10_5_6_b3_b4
            · exact ok_root_10_5_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
            · exact ok_root_10_5_6_b3_b6
            · exact ok_root_10_5_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
            · exact ok_root_10_5_6_b3_b8
            · exact ok_root_10_5_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_10_5_6_b3_b10
            · exact ok_root_10_5_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_10_5_6_b3_b12
            · exact ok_root_10_5_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2026)
            · exact ok_root_10_5_6_b3_b14
            · exact ok_root_10_5_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_10_5_6_b3_b16
            · exact ok_root_10_5_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_10_5_6_b3_b18
            · exact ok_root_10_5_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_10_5_6_b3_b20
            · exact ok_root_10_5_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_10_5_6_b3_b22
            · exact ok_root_10_5_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2355)
            · exact ok_root_10_5_6_b3_b24
            · exact ok_root_10_5_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
            · exact ok_root_10_5_6_b3_b26
            · exact ok_root_10_5_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
            · exact ok_root_10_5_6_b3_b28
            · exact ok_root_10_5_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_10_5_6_b3_b30
            · exact ok_root_10_5_6_b3_b31

private theorem ok_root_10_5_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_6.l suffix2586 = some suffix2591 := by decide +kernel

private theorem ok_root_10_5_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_6.r suffix2591 = some suffix2712 := by decide +kernel

private theorem ok_root_10_5_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_6.l suffix2712 = some suffix2721 := by decide +kernel

private theorem ok_root_10_5_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.l suffix2722 = some suffix2737 := by decide +kernel

private theorem ok_root_10_5_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.r suffix2737 = some suffix2746 := by decide +kernel

private theorem ok_root_10_5_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.l suffix2746 = some suffix2757 := by decide +kernel

private theorem ok_root_10_5_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.r suffix2757 = some suffix2767 := by decide +kernel

private theorem ok_root_10_5_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.l suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_10_5_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.r suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_10_5_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.l suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_10_5_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.r suffix2767 = some suffix2767 := by decide +kernel

private theorem ok_root_10_5_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.l suffix2767 = some suffix2777 := by decide +kernel

private theorem ok_root_10_5_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.r suffix2777 = some suffix2790 := by decide +kernel

private theorem ok_root_10_5_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.l suffix2790 = some suffix2801 := by decide +kernel

private theorem ok_root_10_5_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.r suffix2801 = some suffix2821 := by decide +kernel

private theorem ok_root_10_5_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.l suffix2821 = some suffix2821 := by decide +kernel

private theorem ok_root_10_5_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.r suffix2821 = some suffix2821 := by decide +kernel

private theorem ok_root_10_5_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l suffix2821 = some suffix2821 := by decide +kernel

private theorem ok_root_10_5_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r suffix2821 = some suffix2822 := by decide +kernel

private theorem ok_root_10_5_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.l suffix2822 = some suffix2855 := by decide +kernel

private theorem ok_root_10_5_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.r suffix2855 = some suffix2886 := by decide +kernel

private theorem ok_root_10_5_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.l suffix2886 = some suffix2918 := by decide +kernel

private theorem ok_root_10_5_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.r suffix2918 = some suffix2950 := by decide +kernel

private theorem ok_root_10_5_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.l suffix2950 = some suffix2951 := by decide +kernel

private theorem ok_root_10_5_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.r suffix2951 = some suffix2952 := by decide +kernel

private theorem ok_root_10_5_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.l suffix2952 = some suffix2953 := by decide +kernel

private theorem ok_root_10_5_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.r suffix2953 = some suffix2954 := by decide +kernel

private theorem ok_root_10_5_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.l suffix2954 = some suffix2985 := by decide +kernel

private theorem ok_root_10_5_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.r suffix2985 = some suffix3018 := by decide +kernel

private theorem ok_root_10_5_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.l suffix3018 = some suffix3049 := by decide +kernel

private theorem ok_root_10_5_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.r suffix3049 = some suffix3082 := by decide +kernel

private theorem ok_root_10_5_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.l suffix3082 = some suffix3083 := by decide +kernel

private theorem ok_root_10_5_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.r suffix3083 = some suffix3084 := by decide +kernel

private theorem ok_root_10_5_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l suffix3084 = some suffix3085 := by decide +kernel

private theorem ok_root_10_5_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r suffix3085 = some suffix3086 := by decide +kernel

private theorem ok_root_10_5_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_6.r suffix2721 = some suffix3086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.r T4_5.r T5_6.r suffix2722 = some suffix3086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2737)
            · exact ok_root_10_5_6_b7_b0
            · exact ok_root_10_5_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
            · exact ok_root_10_5_6_b7_b2
            · exact ok_root_10_5_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_10_5_6_b7_b4
            · exact ok_root_10_5_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_10_5_6_b7_b6
            · exact ok_root_10_5_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_10_5_6_b7_b8
            · exact ok_root_10_5_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_10_5_6_b7_b10
            · exact ok_root_10_5_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
            · exact ok_root_10_5_6_b7_b12
            · exact ok_root_10_5_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
            · exact ok_root_10_5_6_b7_b14
            · exact ok_root_10_5_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_10_5_6_b7_b16
            · exact ok_root_10_5_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
            · exact ok_root_10_5_6_b7_b18
            · exact ok_root_10_5_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_10_5_6_b7_b20
            · exact ok_root_10_5_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_10_5_6_b7_b22
            · exact ok_root_10_5_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
            · exact ok_root_10_5_6_b7_b24
            · exact ok_root_10_5_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
            · exact ok_root_10_5_6_b7_b26
            · exact ok_root_10_5_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3083)
            · exact ok_root_10_5_6_b7_b28
            · exact ok_root_10_5_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
            · exact ok_root_10_5_6_b7_b30
            · exact ok_root_10_5_6_b7_b31

private theorem ok_root_10_5_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.l suffix3086 = some suffix3087 := by decide +kernel

private theorem ok_root_10_5_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_6.r suffix3087 = some suffix3119 := by decide +kernel

private theorem ok_root_10_5_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.l suffix3119 = some suffix3122 := by decide +kernel

private theorem ok_root_10_5_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_6.r suffix3122 = some suffix3308 := by decide +kernel

private theorem ok_root_10_5_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.l suffix3308 = some suffix3308 := by decide +kernel

private theorem ok_root_10_5_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_6.r suffix3308 = some suffix3311 := by decide +kernel

private theorem ok_root_10_5_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.l suffix3311 = some suffix3312 := by decide +kernel

private theorem ok_root_10_5_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_6.r suffix3312 = some suffix3391 := by decide +kernel

private theorem ok_root_10_5_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.l suffix3391 = some suffix3493 := by decide +kernel

private theorem ok_root_10_5_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix3494 = some suffix3527 := by decide +kernel

private theorem ok_root_10_5_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix3527 = some suffix3528 := by decide +kernel

private theorem ok_root_10_5_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix3528 = some suffix3561 := by decide +kernel

private theorem ok_root_10_5_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix3561 = some suffix3594 := by decide +kernel

private theorem ok_root_10_5_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix3594 = some suffix3627 := by decide +kernel

private theorem ok_root_10_5_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix3627 = some suffix3660 := by decide +kernel

private theorem ok_root_10_5_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix3660 = some suffix3693 := by decide +kernel

private theorem ok_root_10_5_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix3693 = some suffix3726 := by decide +kernel

private theorem ok_root_10_5_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix3726 = some suffix3727 := by decide +kernel

private theorem ok_root_10_5_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix3727 = some suffix3728 := by decide +kernel

private theorem ok_root_10_5_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix3728 = some suffix3761 := by decide +kernel

private theorem ok_root_10_5_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix3761 = some suffix3794 := by decide +kernel

private theorem ok_root_10_5_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix3794 = some suffix3820 := by decide +kernel

private theorem ok_root_10_5_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix3820 = some suffix3852 := by decide +kernel

private theorem ok_root_10_5_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix3852 = some suffix3885 := by decide +kernel

private theorem ok_root_10_5_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix3885 = some suffix3918 := by decide +kernel

private theorem ok_root_10_5_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix3918 = some suffix3919 := by decide +kernel

private theorem ok_root_10_5_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix3919 = some suffix3920 := by decide +kernel

private theorem ok_root_10_5_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix3920 = some suffix3948 := by decide +kernel

private theorem ok_root_10_5_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix3948 = some suffix3980 := by decide +kernel

private theorem ok_root_10_5_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix3980 = some suffix4009 := by decide +kernel

private theorem ok_root_10_5_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix4009 = some suffix4039 := by decide +kernel

private theorem ok_root_10_5_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix4039 = some suffix4072 := by decide +kernel

private theorem ok_root_10_5_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix4072 = some suffix4105 := by decide +kernel

private theorem ok_root_10_5_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix4105 = some suffix4106 := by decide +kernel

private theorem ok_root_10_5_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix4106 = some suffix4107 := by decide +kernel

private theorem ok_root_10_5_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix4107 = some suffix4131 := by decide +kernel

private theorem ok_root_10_5_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix4131 = some suffix4164 := by decide +kernel

private theorem ok_root_10_5_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix4164 = some suffix4187 := by decide +kernel

private theorem ok_root_10_5_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix4187 = some suffix4220 := by decide +kernel

private theorem ok_root_10_5_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix4220 = some suffix4253 := by decide +kernel

private theorem ok_root_10_5_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix4253 = some suffix4286 := by decide +kernel

private theorem ok_root_10_5_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.r suffix3493 = some suffix4286 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.l T4_5.l T5_6.r suffix3494 = some suffix4286
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_10_5_6_b17_b0
            · exact ok_root_10_5_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_10_5_6_b17_b2
            · exact ok_root_10_5_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
            · exact ok_root_10_5_6_b17_b4
            · exact ok_root_10_5_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
            · exact ok_root_10_5_6_b17_b6
            · exact ok_root_10_5_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
            · exact ok_root_10_5_6_b17_b8
            · exact ok_root_10_5_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
            · exact ok_root_10_5_6_b17_b10
            · exact ok_root_10_5_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
            · exact ok_root_10_5_6_b17_b12
            · exact ok_root_10_5_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3885)
            · exact ok_root_10_5_6_b17_b14
            · exact ok_root_10_5_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3919)
            · exact ok_root_10_5_6_b17_b16
            · exact ok_root_10_5_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
            · exact ok_root_10_5_6_b17_b18
            · exact ok_root_10_5_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_10_5_6_b17_b20
            · exact ok_root_10_5_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_10_5_6_b17_b22
            · exact ok_root_10_5_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_10_5_6_b17_b24
            · exact ok_root_10_5_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
            · exact ok_root_10_5_6_b17_b26
            · exact ok_root_10_5_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4187)
            · exact ok_root_10_5_6_b17_b28
            · exact ok_root_10_5_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4253)
            · exact ok_root_10_5_6_b17_b30
            · exact ok_root_10_5_6_b17_b31

private theorem ok_root_10_5_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_6.l suffix4286 = some suffix4365 := by decide +kernel

private theorem ok_root_10_5_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l suffix4366 = some suffix4399 := by decide +kernel

private theorem ok_root_10_5_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r suffix4399 = some suffix4432 := by decide +kernel

private theorem ok_root_10_5_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l suffix4432 = some suffix4461 := by decide +kernel

private theorem ok_root_10_5_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r suffix4461 = some suffix4494 := by decide +kernel

private theorem ok_root_10_5_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l suffix4494 = some suffix4527 := by decide +kernel

private theorem ok_root_10_5_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r suffix4527 = some suffix4560 := by decide +kernel

private theorem ok_root_10_5_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l suffix4560 = some suffix4593 := by decide +kernel

private theorem ok_root_10_5_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r suffix4593 = some suffix4626 := by decide +kernel

private theorem ok_root_10_5_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l suffix4626 = some suffix4659 := by decide +kernel

private theorem ok_root_10_5_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r suffix4659 = some suffix4692 := by decide +kernel

private theorem ok_root_10_5_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.l suffix4692 = some suffix4721 := by decide +kernel

private theorem ok_root_10_5_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.r suffix4721 = some suffix4754 := by decide +kernel

private theorem ok_root_10_5_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.l suffix4754 = some suffix4787 := by decide +kernel

private theorem ok_root_10_5_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.r suffix4787 = some suffix4820 := by decide +kernel

private theorem ok_root_10_5_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.l suffix4820 = some suffix4853 := by decide +kernel

private theorem ok_root_10_5_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.r suffix4853 = some suffix4886 := by decide +kernel

private theorem ok_root_10_5_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.l suffix4886 = some suffix4906 := by decide +kernel

private theorem ok_root_10_5_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.l T5_6.r.r suffix4906 = some suffix4939 := by decide +kernel

private theorem ok_root_10_5_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.l suffix4939 = some suffix4949 := by decide +kernel

private theorem ok_root_10_5_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.r T5_6.r.r suffix4949 = some suffix4972 := by decide +kernel

private theorem ok_root_10_5_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.l suffix4972 = some suffix5005 := by decide +kernel

private theorem ok_root_10_5_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.l T5_6.r.r suffix5005 = some suffix5038 := by decide +kernel

private theorem ok_root_10_5_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.l suffix5038 = some suffix5062 := by decide +kernel

private theorem ok_root_10_5_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.r T5_6.r.r suffix5062 = some suffix5095 := by decide +kernel

private theorem ok_root_10_5_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.l suffix5095 = some suffix5119 := by decide +kernel

private theorem ok_root_10_5_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.l T5_6.r.r suffix5119 = some suffix5152 := by decide +kernel

private theorem ok_root_10_5_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.l suffix5152 = some suffix5153 := by decide +kernel

private theorem ok_root_10_5_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.r T5_6.r.r suffix5153 = some suffix5184 := by decide +kernel

private theorem ok_root_10_5_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.l suffix5184 = some suffix5217 := by decide +kernel

private theorem ok_root_10_5_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.l T5_6.r.r suffix5217 = some suffix5250 := by decide +kernel

private theorem ok_root_10_5_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.l suffix5250 = some suffix5278 := by decide +kernel

private theorem ok_root_10_5_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.r T5_6.r.r suffix5278 = some suffix5311 := by decide +kernel

private theorem ok_root_10_5_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_6.r suffix4365 = some suffix5311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.l T4_5.r T5_6.r suffix4366 = some suffix5311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4886)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_10_5_6_b19_b0
            · exact ok_root_10_5_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_10_5_6_b19_b2
            · exact ok_root_10_5_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4527)
            · exact ok_root_10_5_6_b19_b4
            · exact ok_root_10_5_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
            · exact ok_root_10_5_6_b19_b6
            · exact ok_root_10_5_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
            · exact ok_root_10_5_6_b19_b8
            · exact ok_root_10_5_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4721)
            · exact ok_root_10_5_6_b19_b10
            · exact ok_root_10_5_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
            · exact ok_root_10_5_6_b19_b12
            · exact ok_root_10_5_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4853)
            · exact ok_root_10_5_6_b19_b14
            · exact ok_root_10_5_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4906)
            · exact ok_root_10_5_6_b19_b16
            · exact ok_root_10_5_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_10_5_6_b19_b18
            · exact ok_root_10_5_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_10_5_6_b19_b20
            · exact ok_root_10_5_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_10_5_6_b19_b22
            · exact ok_root_10_5_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_10_5_6_b19_b24
            · exact ok_root_10_5_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_10_5_6_b19_b26
            · exact ok_root_10_5_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5217)
            · exact ok_root_10_5_6_b19_b28
            · exact ok_root_10_5_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
            · exact ok_root_10_5_6_b19_b30
            · exact ok_root_10_5_6_b19_b31

private theorem ok_root_10_5_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_5.l T5_6.l suffix5311 = some suffix5321 := by decide +kernel

private theorem ok_root_10_5_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.l.l T5_6.r.l suffix5322 = some suffix5323 := by decide +kernel

private theorem ok_root_10_5_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.l.l T5_6.r.r suffix5323 = some suffix5345 := by decide +kernel

private theorem ok_root_10_5_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.l.r T5_6.r.l suffix5345 = some suffix5378 := by decide +kernel

private theorem ok_root_10_5_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.l.r T5_6.r.r suffix5378 = some suffix5411 := by decide +kernel

private theorem ok_root_10_5_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.l.l T5_6.r.l suffix5411 = some suffix5412 := by decide +kernel

private theorem ok_root_10_5_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.l.l T5_6.r.r suffix5412 = some suffix5413 := by decide +kernel

private theorem ok_root_10_5_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.l.r T5_6.r.l suffix5413 = some suffix5414 := by decide +kernel

private theorem ok_root_10_5_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.l.r T5_6.r.r suffix5414 = some suffix5415 := by decide +kernel

private theorem ok_root_10_5_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.l.l T5_6.r.l suffix5415 = some suffix5416 := by decide +kernel

private theorem ok_root_10_5_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.l.l T5_6.r.r suffix5416 = some suffix5417 := by decide +kernel

private theorem ok_root_10_5_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.l.r T5_6.r.l suffix5417 = some suffix5447 := by decide +kernel

private theorem ok_root_10_5_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.l.r T5_6.r.r suffix5447 = some suffix5480 := by decide +kernel

private theorem ok_root_10_5_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.l.l T5_6.r.l suffix5480 = some suffix5480 := by decide +kernel

private theorem ok_root_10_5_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.l.l T5_6.r.r suffix5480 = some suffix5481 := by decide +kernel

private theorem ok_root_10_5_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.l.r T5_6.r.l suffix5481 = some suffix5482 := by decide +kernel

private theorem ok_root_10_5_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.l.r T5_6.r.r suffix5482 = some suffix5483 := by decide +kernel

private theorem ok_root_10_5_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.l.l T5_6.r.l suffix5483 = some suffix5503 := by decide +kernel

private theorem ok_root_10_5_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.l.l T5_6.r.r suffix5503 = some suffix5504 := by decide +kernel

private theorem ok_root_10_5_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.l.r T5_6.r.l suffix5504 = some suffix5536 := by decide +kernel

private theorem ok_root_10_5_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.l.r T5_6.r.r suffix5536 = some suffix5569 := by decide +kernel

private theorem ok_root_10_5_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.l.l T5_6.r.l suffix5569 = some suffix5570 := by decide +kernel

private theorem ok_root_10_5_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.l.l T5_6.r.r suffix5570 = some suffix5571 := by decide +kernel

private theorem ok_root_10_5_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.l.r T5_6.r.l suffix5571 = some suffix5572 := by decide +kernel

private theorem ok_root_10_5_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.l.r T5_6.r.r suffix5572 = some suffix5573 := by decide +kernel

private theorem ok_root_10_5_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.l.l T5_6.r.l suffix5573 = some suffix5585 := by decide +kernel

private theorem ok_root_10_5_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.l.l T5_6.r.r suffix5585 = some suffix5610 := by decide +kernel

private theorem ok_root_10_5_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.l.r T5_6.r.l suffix5610 = some suffix5641 := by decide +kernel

private theorem ok_root_10_5_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.l.r T5_6.r.r suffix5641 = some suffix5674 := by decide +kernel

private theorem ok_root_10_5_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.l.l T5_6.r.l suffix5674 = some suffix5675 := by decide +kernel

private theorem ok_root_10_5_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.l.l T5_6.r.r suffix5675 = some suffix5676 := by decide +kernel

private theorem ok_root_10_5_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.l.r T5_6.r.l suffix5676 = some suffix5677 := by decide +kernel

private theorem ok_root_10_5_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.l.r T5_6.r.r suffix5677 = some suffix5678 := by decide +kernel

private theorem ok_root_10_5_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_5.l T5_6.r suffix5321 = some suffix5678 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.r T4_5.l T5_6.r suffix5322 = some suffix5678
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5483)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
            · exact ok_root_10_5_6_b21_b0
            · exact ok_root_10_5_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5378)
            · exact ok_root_10_5_6_b21_b2
            · exact ok_root_10_5_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_10_5_6_b21_b4
            · exact ok_root_10_5_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_10_5_6_b21_b6
            · exact ok_root_10_5_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5416)
            · exact ok_root_10_5_6_b21_b8
            · exact ok_root_10_5_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5447)
            · exact ok_root_10_5_6_b21_b10
            · exact ok_root_10_5_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
            · exact ok_root_10_5_6_b21_b12
            · exact ok_root_10_5_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
            · exact ok_root_10_5_6_b21_b14
            · exact ok_root_10_5_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5573)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
            · exact ok_root_10_5_6_b21_b16
            · exact ok_root_10_5_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
            · exact ok_root_10_5_6_b21_b18
            · exact ok_root_10_5_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_10_5_6_b21_b20
            · exact ok_root_10_5_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5572)
            · exact ok_root_10_5_6_b21_b22
            · exact ok_root_10_5_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
            · exact ok_root_10_5_6_b21_b24
            · exact ok_root_10_5_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5641)
            · exact ok_root_10_5_6_b21_b26
            · exact ok_root_10_5_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5675)
            · exact ok_root_10_5_6_b21_b28
            · exact ok_root_10_5_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_10_5_6_b21_b30
            · exact ok_root_10_5_6_b21_b31

private theorem ok_root_10_5_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_5.r T5_6.l suffix5678 = some suffix5688 := by decide +kernel

private theorem ok_root_10_5_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.l suffix5689 = some suffix5722 := by decide +kernel

private theorem ok_root_10_5_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.r suffix5722 = some suffix5755 := by decide +kernel

private theorem ok_root_10_5_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.l suffix5755 = some suffix5784 := by decide +kernel

private theorem ok_root_10_5_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.r suffix5784 = some suffix5817 := by decide +kernel

private theorem ok_root_10_5_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.l suffix5817 = some suffix5818 := by decide +kernel

private theorem ok_root_10_5_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.r suffix5818 = some suffix5819 := by decide +kernel

private theorem ok_root_10_5_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.l suffix5819 = some suffix5820 := by decide +kernel

private theorem ok_root_10_5_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.r suffix5820 = some suffix5821 := by decide +kernel

private theorem ok_root_10_5_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.l suffix5821 = some suffix5854 := by decide +kernel

private theorem ok_root_10_5_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.r suffix5854 = some suffix5887 := by decide +kernel

private theorem ok_root_10_5_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.l suffix5887 = some suffix5920 := by decide +kernel

private theorem ok_root_10_5_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.r suffix5920 = some suffix5953 := by decide +kernel

private theorem ok_root_10_5_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.l suffix5953 = some suffix5954 := by decide +kernel

private theorem ok_root_10_5_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.r suffix5954 = some suffix5955 := by decide +kernel

private theorem ok_root_10_5_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l suffix5955 = some suffix5956 := by decide +kernel

private theorem ok_root_10_5_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r suffix5956 = some suffix5957 := by decide +kernel

private theorem ok_root_10_5_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.l suffix5957 = some suffix5989 := by decide +kernel

private theorem ok_root_10_5_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.l T5_6.r.r suffix5989 = some suffix6022 := by decide +kernel

private theorem ok_root_10_5_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.l suffix6022 = some suffix6038 := by decide +kernel

private theorem ok_root_10_5_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.r T5_6.r.r suffix6038 = some suffix6068 := by decide +kernel

private theorem ok_root_10_5_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.l suffix6068 = some suffix6069 := by decide +kernel

private theorem ok_root_10_5_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.l T5_6.r.r suffix6069 = some suffix6070 := by decide +kernel

private theorem ok_root_10_5_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.l suffix6070 = some suffix6071 := by decide +kernel

private theorem ok_root_10_5_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.r T5_6.r.r suffix6071 = some suffix6072 := by decide +kernel

private theorem ok_root_10_5_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.l suffix6072 = some suffix6105 := by decide +kernel

private theorem ok_root_10_5_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.l T5_6.r.r suffix6105 = some suffix6138 := by decide +kernel

private theorem ok_root_10_5_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.l suffix6138 = some suffix6166 := by decide +kernel

private theorem ok_root_10_5_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.r T5_6.r.r suffix6166 = some suffix6199 := by decide +kernel

private theorem ok_root_10_5_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.l suffix6199 = some suffix6200 := by decide +kernel

private theorem ok_root_10_5_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.l T5_6.r.r suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_10_5_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.l suffix6201 = some suffix6202 := by decide +kernel

private theorem ok_root_10_5_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.r T5_6.r.r suffix6202 = some suffix6203 := by decide +kernel

private theorem ok_root_10_5_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_5.r T5_6.r suffix5688 = some suffix6203 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.r T4_5.r T5_6.r suffix5689 = some suffix6203
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5957)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5722)
            · exact ok_root_10_5_6_b23_b0
            · exact ok_root_10_5_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5784)
            · exact ok_root_10_5_6_b23_b2
            · exact ok_root_10_5_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
            · exact ok_root_10_5_6_b23_b4
            · exact ok_root_10_5_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5820)
            · exact ok_root_10_5_6_b23_b6
            · exact ok_root_10_5_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5854)
            · exact ok_root_10_5_6_b23_b8
            · exact ok_root_10_5_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5920)
            · exact ok_root_10_5_6_b23_b10
            · exact ok_root_10_5_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5954)
            · exact ok_root_10_5_6_b23_b12
            · exact ok_root_10_5_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5956)
            · exact ok_root_10_5_6_b23_b14
            · exact ok_root_10_5_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5989)
            · exact ok_root_10_5_6_b23_b16
            · exact ok_root_10_5_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_10_5_6_b23_b18
            · exact ok_root_10_5_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6069)
            · exact ok_root_10_5_6_b23_b20
            · exact ok_root_10_5_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
            · exact ok_root_10_5_6_b23_b22
            · exact ok_root_10_5_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6105)
            · exact ok_root_10_5_6_b23_b24
            · exact ok_root_10_5_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6166)
            · exact ok_root_10_5_6_b23_b26
            · exact ok_root_10_5_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
            · exact ok_root_10_5_6_b23_b28
            · exact ok_root_10_5_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
            · exact ok_root_10_5_6_b23_b30
            · exact ok_root_10_5_6_b23_b31

private theorem ok_root_10_5_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_5.l T5_6.l suffix6203 = some suffix6204 := by decide +kernel

private theorem ok_root_10_5_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_5.l T5_6.r suffix6204 = some suffix6338 := by decide +kernel

private theorem ok_root_10_5_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_5.r T5_6.l suffix6338 = some suffix6339 := by decide +kernel

private theorem ok_root_10_5_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.l T5_6.r.l suffix6340 = some suffix6341 := by decide +kernel

private theorem ok_root_10_5_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.l T5_6.r.r suffix6341 = some suffix6374 := by decide +kernel

private theorem ok_root_10_5_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.r T5_6.r.l suffix6374 = some suffix6375 := by decide +kernel

private theorem ok_root_10_5_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.r T5_6.r.r suffix6375 = some suffix6408 := by decide +kernel

private theorem ok_root_10_5_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.l T5_6.r.l suffix6408 = some suffix6409 := by decide +kernel

private theorem ok_root_10_5_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.l T5_6.r.r suffix6409 = some suffix6442 := by decide +kernel

private theorem ok_root_10_5_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.r T5_6.r.l suffix6442 = some suffix6443 := by decide +kernel

private theorem ok_root_10_5_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.r T5_6.r.r suffix6443 = some suffix6476 := by decide +kernel

private theorem ok_root_10_5_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.l T5_6.r.l suffix6476 = some suffix6476 := by decide +kernel

private theorem ok_root_10_5_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.l T5_6.r.r suffix6476 = some suffix6477 := by decide +kernel

private theorem ok_root_10_5_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.r T5_6.r.l suffix6477 = some suffix6477 := by decide +kernel

private theorem ok_root_10_5_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.r T5_6.r.r suffix6477 = some suffix6478 := by decide +kernel

private theorem ok_root_10_5_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.l T5_6.r.l suffix6478 = some suffix6479 := by decide +kernel

private theorem ok_root_10_5_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.l T5_6.r.r suffix6479 = some suffix6480 := by decide +kernel

private theorem ok_root_10_5_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.r T5_6.r.l suffix6480 = some suffix6481 := by decide +kernel

private theorem ok_root_10_5_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.r T5_6.r.r suffix6481 = some suffix6482 := by decide +kernel

private theorem ok_root_10_5_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.l T5_6.r.l suffix6482 = some suffix6483 := by decide +kernel

private theorem ok_root_10_5_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.l T5_6.r.r suffix6483 = some suffix6514 := by decide +kernel

private theorem ok_root_10_5_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.r T5_6.r.l suffix6514 = some suffix6515 := by decide +kernel

private theorem ok_root_10_5_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.r T5_6.r.r suffix6515 = some suffix6540 := by decide +kernel

private theorem ok_root_10_5_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.l T5_6.r.l suffix6540 = some suffix6541 := by decide +kernel

private theorem ok_root_10_5_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.l T5_6.r.r suffix6541 = some suffix6574 := by decide +kernel

private theorem ok_root_10_5_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.r T5_6.r.l suffix6574 = some suffix6575 := by decide +kernel

private theorem ok_root_10_5_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.r T5_6.r.r suffix6575 = some suffix6608 := by decide +kernel

private theorem ok_root_10_5_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.l T5_6.r.l suffix6608 = some suffix6608 := by decide +kernel

private theorem ok_root_10_5_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.l T5_6.r.r suffix6608 = some suffix6609 := by decide +kernel

private theorem ok_root_10_5_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.r T5_6.r.l suffix6609 = some suffix6609 := by decide +kernel

private theorem ok_root_10_5_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.r T5_6.r.r suffix6609 = some suffix6610 := by decide +kernel

private theorem ok_root_10_5_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.l T5_6.r.l suffix6610 = some suffix6611 := by decide +kernel

private theorem ok_root_10_5_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.l T5_6.r.r suffix6611 = some suffix6612 := by decide +kernel

private theorem ok_root_10_5_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.r T5_6.r.l suffix6612 = some suffix6613 := by decide +kernel

private theorem ok_root_10_5_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_6.r.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.r T5_6.r.r suffix6613 = some suffix6614 := by decide +kernel

private theorem ok_root_10_5_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_5.r T5_6.r suffix6339 = some suffix6614 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.l T4_5.r T5_6.r suffix6340 = some suffix6614
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6482)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6341)
            · exact ok_root_10_5_6_b27_b0
            · exact ok_root_10_5_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6375)
            · exact ok_root_10_5_6_b27_b2
            · exact ok_root_10_5_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
            · exact ok_root_10_5_6_b27_b4
            · exact ok_root_10_5_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6443)
            · exact ok_root_10_5_6_b27_b6
            · exact ok_root_10_5_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6476)
            · exact ok_root_10_5_6_b27_b8
            · exact ok_root_10_5_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6477)
            · exact ok_root_10_5_6_b27_b10
            · exact ok_root_10_5_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6479)
            · exact ok_root_10_5_6_b27_b12
            · exact ok_root_10_5_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6481)
            · exact ok_root_10_5_6_b27_b14
            · exact ok_root_10_5_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
            · exact ok_root_10_5_6_b27_b16
            · exact ok_root_10_5_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6515)
            · exact ok_root_10_5_6_b27_b18
            · exact ok_root_10_5_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6541)
            · exact ok_root_10_5_6_b27_b20
            · exact ok_root_10_5_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6575)
            · exact ok_root_10_5_6_b27_b22
            · exact ok_root_10_5_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6608)
            · exact ok_root_10_5_6_b27_b24
            · exact ok_root_10_5_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
            · exact ok_root_10_5_6_b27_b26
            · exact ok_root_10_5_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
            · exact ok_root_10_5_6_b27_b28
            · exact ok_root_10_5_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6613)
            · exact ok_root_10_5_6_b27_b30
            · exact ok_root_10_5_6_b27_b31

private theorem ok_root_10_5_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_5.l T5_6.l suffix6614 = some suffix6615 := by decide +kernel

private theorem ok_root_10_5_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_5.l T5_6.r suffix6615 = some suffix6690 := by decide +kernel

private theorem ok_root_10_5_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_5.r T5_6.l suffix6690 = some suffix6691 := by decide +kernel

private theorem ok_root_10_5_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_5.r T5_6.r suffix6691 = some suffix6848 := by decide +kernel

private theorem ok_root_10_5_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_6.v) T1_8 T2_11 T3_10 T4_5 T5_6 suffix886 = some suffix6848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_5 T5_6 suffix887 = some suffix6848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3086)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_10_5_6_b0
            · exact ok_root_10_5_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
            · exact ok_root_10_5_6_b2
            · exact ok_root_10_5_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_10_5_6_b4
            · exact ok_root_10_5_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2721)
            · exact ok_root_10_5_6_b6
            · exact ok_root_10_5_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
            · exact ok_root_10_5_6_b8
            · exact ok_root_10_5_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_10_5_6_b10
            · exact ok_root_10_5_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_10_5_6_b12
            · exact ok_root_10_5_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
            · exact ok_root_10_5_6_b14
            · exact ok_root_10_5_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_10_5_6_b16
            · exact ok_root_10_5_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4365)
            · exact ok_root_10_5_6_b18
            · exact ok_root_10_5_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5321)
            · exact ok_root_10_5_6_b20
            · exact ok_root_10_5_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5688)
            · exact ok_root_10_5_6_b22
            · exact ok_root_10_5_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
            · exact ok_root_10_5_6_b24
            · exact ok_root_10_5_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_10_5_6_b26
            · exact ok_root_10_5_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6615)
            · exact ok_root_10_5_6_b28
            · exact ok_root_10_5_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
            · exact ok_root_10_5_6_b30
            · exact ok_root_10_5_6_b31

private theorem ok_root_10_5_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.l suffix6849 = some suffix6948 := by decide +kernel

private theorem ok_root_10_5_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_7.r suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_10_5_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_10_5_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix6951 = some suffix6951 := by decide +kernel

private theorem ok_root_10_5_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix6951 = some suffix6952 := by decide +kernel

private theorem ok_root_10_5_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix6952 = some suffix6952 := by decide +kernel

private theorem ok_root_10_5_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix6952 = some suffix6959 := by decide +kernel

private theorem ok_root_10_5_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix6959 = some suffix6959 := by decide +kernel

private theorem ok_root_10_5_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix6959 = some suffix6965 := by decide +kernel

private theorem ok_root_10_5_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix6965 = some suffix6965 := by decide +kernel

private theorem ok_root_10_5_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix6965 = some suffix6984 := by decide +kernel

private theorem ok_root_10_5_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix6984 = some suffix6985 := by decide +kernel

private theorem ok_root_10_5_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix6985 = some suffix6998 := by decide +kernel

private theorem ok_root_10_5_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix6998 = some suffix6999 := by decide +kernel

private theorem ok_root_10_5_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix6999 = some suffix7016 := by decide +kernel

private theorem ok_root_10_5_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7016 = some suffix7017 := by decide +kernel

private theorem ok_root_10_5_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7017 = some suffix7038 := by decide +kernel

private theorem ok_root_10_5_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7038 = some suffix7039 := by decide +kernel

private theorem ok_root_10_5_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7039 = some suffix7040 := by decide +kernel

private theorem ok_root_10_5_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7040 = some suffix7041 := by decide +kernel

private theorem ok_root_10_5_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7041 = some suffix7042 := by decide +kernel

private theorem ok_root_10_5_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7042 = some suffix7043 := by decide +kernel

private theorem ok_root_10_5_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7043 = some suffix7074 := by decide +kernel

private theorem ok_root_10_5_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7074 = some suffix7075 := by decide +kernel

private theorem ok_root_10_5_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7075 = some suffix7102 := by decide +kernel

private theorem ok_root_10_5_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7102 = some suffix7103 := by decide +kernel

private theorem ok_root_10_5_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7103 = some suffix7136 := by decide +kernel

private theorem ok_root_10_5_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7136 = some suffix7137 := by decide +kernel

private theorem ok_root_10_5_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix7137 = some suffix7169 := by decide +kernel

private theorem ok_root_10_5_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix7169 = some suffix7170 := by decide +kernel

private theorem ok_root_10_5_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix7170 = some suffix7203 := by decide +kernel

private theorem ok_root_10_5_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7203 = some suffix7222 := by decide +kernel

private theorem ok_root_10_5_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7222 = some suffix7255 := by decide +kernel

private theorem ok_root_10_5_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7255 = some suffix7275 := by decide +kernel

private theorem ok_root_10_5_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.l suffix6949 = some suffix7275 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.l suffix6950 = some suffix7275
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_10_5_7_b2_b0
            · exact ok_root_10_5_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
            · exact ok_root_10_5_7_b2_b2
            · exact ok_root_10_5_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_10_5_7_b2_b4
            · exact ok_root_10_5_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6965)
            · exact ok_root_10_5_7_b2_b6
            · exact ok_root_10_5_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6984)
            · exact ok_root_10_5_7_b2_b8
            · exact ok_root_10_5_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6998)
            · exact ok_root_10_5_7_b2_b10
            · exact ok_root_10_5_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7016)
            · exact ok_root_10_5_7_b2_b12
            · exact ok_root_10_5_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7038)
            · exact ok_root_10_5_7_b2_b14
            · exact ok_root_10_5_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7103)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7040)
            · exact ok_root_10_5_7_b2_b16
            · exact ok_root_10_5_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
            · exact ok_root_10_5_7_b2_b18
            · exact ok_root_10_5_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
            · exact ok_root_10_5_7_b2_b20
            · exact ok_root_10_5_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
            · exact ok_root_10_5_7_b2_b22
            · exact ok_root_10_5_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
            · exact ok_root_10_5_7_b2_b24
            · exact ok_root_10_5_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7169)
            · exact ok_root_10_5_7_b2_b26
            · exact ok_root_10_5_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
            · exact ok_root_10_5_7_b2_b28
            · exact ok_root_10_5_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_10_5_7_b2_b30
            · exact ok_root_10_5_7_b2_b31

private theorem ok_root_10_5_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_5.r T5_7.r suffix7275 = some suffix7276 := by decide +kernel

private theorem ok_root_10_5_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.l suffix7276 = some suffix7291 := by decide +kernel

private theorem ok_root_10_5_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.l T5_7.r suffix7291 = some suffix7291 := by decide +kernel

private theorem ok_root_10_5_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.l suffix7291 = some suffix7421 := by decide +kernel

private theorem ok_root_10_5_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_5.r T5_7.r suffix7421 = some suffix7422 := by decide +kernel

private theorem ok_root_10_5_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.l suffix7422 = some suffix7457 := by decide +kernel

private theorem ok_root_10_5_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_5.l T5_7.r suffix7457 = some suffix7458 := by decide +kernel

private theorem ok_root_10_5_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7459 = some suffix7460 := by decide +kernel

private theorem ok_root_10_5_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7460 = some suffix7461 := by decide +kernel

private theorem ok_root_10_5_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7461 = some suffix7462 := by decide +kernel

private theorem ok_root_10_5_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7462 = some suffix7463 := by decide +kernel

private theorem ok_root_10_5_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7463 = some suffix7472 := by decide +kernel

private theorem ok_root_10_5_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7472 = some suffix7473 := by decide +kernel

private theorem ok_root_10_5_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7473 = some suffix7491 := by decide +kernel

private theorem ok_root_10_5_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7491 = some suffix7492 := by decide +kernel

private theorem ok_root_10_5_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7492 = some suffix7492 := by decide +kernel

private theorem ok_root_10_5_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7492 = some suffix7492 := by decide +kernel

private theorem ok_root_10_5_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix7492 = some suffix7493 := by decide +kernel

private theorem ok_root_10_5_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix7493 = some suffix7493 := by decide +kernel

private theorem ok_root_10_5_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix7493 = some suffix7493 := by decide +kernel

private theorem ok_root_10_5_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7493 = some suffix7493 := by decide +kernel

private theorem ok_root_10_5_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7493 = some suffix7494 := by decide +kernel

private theorem ok_root_10_5_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7494 = some suffix7495 := by decide +kernel

private theorem ok_root_10_5_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix7495 = some suffix7527 := by decide +kernel

private theorem ok_root_10_5_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix7527 = some suffix7542 := by decide +kernel

private theorem ok_root_10_5_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix7542 = some suffix7575 := by decide +kernel

private theorem ok_root_10_5_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix7575 = some suffix7596 := by decide +kernel

private theorem ok_root_10_5_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix7596 = some suffix7629 := by decide +kernel

private theorem ok_root_10_5_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix7629 = some suffix7650 := by decide +kernel

private theorem ok_root_10_5_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix7650 = some suffix7683 := by decide +kernel

private theorem ok_root_10_5_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix7683 = some suffix7708 := by decide +kernel

private theorem ok_root_10_5_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_10_5_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix7709 = some suffix7711 := by decide +kernel

private theorem ok_root_10_5_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix7711 = some suffix7712 := by decide +kernel

private theorem ok_root_10_5_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix7712 = some suffix7719 := by decide +kernel

private theorem ok_root_10_5_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix7719 = some suffix7732 := by decide +kernel

private theorem ok_root_10_5_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix7732 = some suffix7735 := by decide +kernel

private theorem ok_root_10_5_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.l.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix7735 = some suffix7760 := by decide +kernel

private theorem ok_root_10_5_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.l.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix7760 = some suffix7779 := by decide +kernel

private theorem ok_root_10_5_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_7.l suffix7458 = some suffix7779 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.r T3_10.l T4_5.r T5_7.l suffix7459 = some suffix7779
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
            · exact ok_root_10_5_7_b10_b0
            · exact ok_root_10_5_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_10_5_7_b10_b2
            · exact ok_root_10_5_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
            · exact ok_root_10_5_7_b10_b4
            · exact ok_root_10_5_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
            · exact ok_root_10_5_7_b10_b6
            · exact ok_root_10_5_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
            · exact ok_root_10_5_7_b10_b8
            · exact ok_root_10_5_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7493)
            · exact ok_root_10_5_7_b10_b10
            · exact ok_root_10_5_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7493)
            · exact ok_root_10_5_7_b10_b12
            · exact ok_root_10_5_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7494)
            · exact ok_root_10_5_7_b10_b14
            · exact ok_root_10_5_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7708)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7527)
            · exact ok_root_10_5_7_b10_b16
            · exact ok_root_10_5_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7575)
            · exact ok_root_10_5_7_b10_b18
            · exact ok_root_10_5_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
            · exact ok_root_10_5_7_b10_b20
            · exact ok_root_10_5_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7683)
            · exact ok_root_10_5_7_b10_b22
            · exact ok_root_10_5_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_10_5_7_b10_b24
            · exact ok_root_10_5_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
            · exact ok_root_10_5_7_b10_b26
            · exact ok_root_10_5_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_10_5_7_b10_b28
            · exact ok_root_10_5_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
            · exact ok_root_10_5_7_b10_b30
            · exact ok_root_10_5_7_b10_b31

private theorem ok_root_10_5_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_5.r T5_7.r suffix7779 = some suffix7786 := by decide +kernel

private theorem ok_root_10_5_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_7.l suffix7786 = some suffix7795 := by decide +kernel

private theorem ok_root_10_5_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_5.l T5_7.r suffix7795 = some suffix7795 := by decide +kernel

private theorem ok_root_10_5_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_7.l suffix7795 = some suffix7924 := by decide +kernel

private theorem ok_root_10_5_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_5.r T5_7.r suffix7924 = some suffix7927 := by decide +kernel

private theorem ok_root_10_5_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_7.l.l suffix7928 = some suffix7929 := by decide +kernel

private theorem ok_root_10_5_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.l T5_7.l.r suffix7929 = some suffix7930 := by decide +kernel

private theorem ok_root_10_5_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_7.l.l suffix7930 = some suffix7931 := by decide +kernel

private theorem ok_root_10_5_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.l.r T5_7.l.r suffix7931 = some suffix7932 := by decide +kernel

private theorem ok_root_10_5_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_7.l.l suffix7932 = some suffix7933 := by decide +kernel

private theorem ok_root_10_5_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.l T5_7.l.r suffix7933 = some suffix7934 := by decide +kernel

private theorem ok_root_10_5_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_7.l.l suffix7934 = some suffix7967 := by decide +kernel

private theorem ok_root_10_5_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.l.r T5_7.l.r suffix7967 = some suffix7968 := by decide +kernel

private theorem ok_root_10_5_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_7.l.l suffix7968 = some suffix7969 := by decide +kernel

private theorem ok_root_10_5_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.l T5_7.l.r suffix7969 = some suffix7970 := by decide +kernel

private theorem ok_root_10_5_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_7.l.l suffix7970 = some suffix8003 := by decide +kernel

private theorem ok_root_10_5_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.l.r T5_7.l.r suffix8003 = some suffix8004 := by decide +kernel

private theorem ok_root_10_5_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_7.l.l suffix8004 = some suffix8025 := by decide +kernel

private theorem ok_root_10_5_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.l T5_7.l.r suffix8025 = some suffix8026 := by decide +kernel

private theorem ok_root_10_5_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_7.l.l suffix8026 = some suffix8059 := by decide +kernel

private theorem ok_root_10_5_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.l.r T5_7.l.r suffix8059 = some suffix8082 := by decide +kernel

private theorem ok_root_10_5_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_7.l.l suffix8082 = some suffix8083 := by decide +kernel

private theorem ok_root_10_5_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.l T5_7.l.r suffix8083 = some suffix8083 := by decide +kernel

private theorem ok_root_10_5_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_7.l.l suffix8083 = some suffix8084 := by decide +kernel

private theorem ok_root_10_5_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.l.r T5_7.l.r suffix8084 = some suffix8085 := by decide +kernel

private theorem ok_root_10_5_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_7.l.l suffix8085 = some suffix8086 := by decide +kernel

private theorem ok_root_10_5_7_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.l T5_7.l.r suffix8086 = some suffix8087 := by decide +kernel

private theorem ok_root_10_5_7_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_7.l.l suffix8087 = some suffix8114 := by decide +kernel

private theorem ok_root_10_5_7_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.l.r T5_7.l.r suffix8114 = some suffix8115 := by decide +kernel

private theorem ok_root_10_5_7_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_7.l.l suffix8115 = some suffix8116 := by decide +kernel

private theorem ok_root_10_5_7_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.l T5_7.l.r suffix8116 = some suffix8117 := by decide +kernel

private theorem ok_root_10_5_7_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_7.l.l suffix8117 = some suffix8149 := by decide +kernel

private theorem ok_root_10_5_7_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.l.r T5_7.l.r suffix8149 = some suffix8150 := by decide +kernel

private theorem ok_root_10_5_7_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_7.l.l suffix8150 = some suffix8174 := by decide +kernel

private theorem ok_root_10_5_7_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.l T5_7.l.r suffix8174 = some suffix8175 := by decide +kernel

private theorem ok_root_10_5_7_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_7.l.l suffix8175 = some suffix8208 := by decide +kernel

private theorem ok_root_10_5_7_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.l.r T5_7.l.r suffix8208 = some suffix8237 := by decide +kernel

private theorem ok_root_10_5_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_7.l suffix7927 = some suffix8237 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.l T4_5.l T5_7.l suffix7928 = some suffix8237
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_10_5_7_b16_b0
            · exact ok_root_10_5_7_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7931)
            · exact ok_root_10_5_7_b16_b2
            · exact ok_root_10_5_7_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
            · exact ok_root_10_5_7_b16_b4
            · exact ok_root_10_5_7_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7967)
            · exact ok_root_10_5_7_b16_b6
            · exact ok_root_10_5_7_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
            · exact ok_root_10_5_7_b16_b8
            · exact ok_root_10_5_7_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8003)
            · exact ok_root_10_5_7_b16_b10
            · exact ok_root_10_5_7_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_10_5_7_b16_b12
            · exact ok_root_10_5_7_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
            · exact ok_root_10_5_7_b16_b14
            · exact ok_root_10_5_7_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_10_5_7_b16_b16
            · exact ok_root_10_5_7_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
            · exact ok_root_10_5_7_b16_b18
            · exact ok_root_10_5_7_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8086)
            · exact ok_root_10_5_7_b16_b20
            · exact ok_root_10_5_7_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8114)
            · exact ok_root_10_5_7_b16_b22
            · exact ok_root_10_5_7_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
            · exact ok_root_10_5_7_b16_b24
            · exact ok_root_10_5_7_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
            · exact ok_root_10_5_7_b16_b26
            · exact ok_root_10_5_7_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
            · exact ok_root_10_5_7_b16_b28
            · exact ok_root_10_5_7_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
            · exact ok_root_10_5_7_b16_b30
            · exact ok_root_10_5_7_b16_b31

private theorem ok_root_10_5_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_5.l T5_7.r suffix8237 = some suffix8242 := by decide +kernel

private theorem ok_root_10_5_7_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix8243 = some suffix8244 := by decide +kernel

private theorem ok_root_10_5_7_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix8244 = some suffix8245 := by decide +kernel

private theorem ok_root_10_5_7_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix8245 = some suffix8246 := by decide +kernel

private theorem ok_root_10_5_7_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix8246 = some suffix8247 := by decide +kernel

private theorem ok_root_10_5_7_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix8247 = some suffix8280 := by decide +kernel

private theorem ok_root_10_5_7_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix8280 = some suffix8281 := by decide +kernel

private theorem ok_root_10_5_7_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix8281 = some suffix8314 := by decide +kernel

private theorem ok_root_10_5_7_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix8314 = some suffix8315 := by decide +kernel

private theorem ok_root_10_5_7_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix8315 = some suffix8348 := by decide +kernel

private theorem ok_root_10_5_7_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix8348 = some suffix8378 := by decide +kernel

private theorem ok_root_10_5_7_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix8378 = some suffix8411 := by decide +kernel

private theorem ok_root_10_5_7_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix8411 = some suffix8439 := by decide +kernel

private theorem ok_root_10_5_7_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix8439 = some suffix8472 := by decide +kernel

private theorem ok_root_10_5_7_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix8472 = some suffix8505 := by decide +kernel

private theorem ok_root_10_5_7_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix8505 = some suffix8538 := by decide +kernel

private theorem ok_root_10_5_7_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix8538 = some suffix8571 := by decide +kernel

private theorem ok_root_10_5_7_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.l suffix8571 = some suffix8572 := by decide +kernel

private theorem ok_root_10_5_7_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.l T5_7.l.r suffix8572 = some suffix8573 := by decide +kernel

private theorem ok_root_10_5_7_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.l suffix8573 = some suffix8574 := by decide +kernel

private theorem ok_root_10_5_7_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.l T4_5.r.r T5_7.l.r suffix8574 = some suffix8575 := by decide +kernel

private theorem ok_root_10_5_7_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.l suffix8575 = some suffix8608 := by decide +kernel

private theorem ok_root_10_5_7_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.l T5_7.l.r suffix8608 = some suffix8609 := by decide +kernel

private theorem ok_root_10_5_7_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.l suffix8609 = some suffix8641 := by decide +kernel

private theorem ok_root_10_5_7_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.l.r T4_5.r.r T5_7.l.r suffix8641 = some suffix8642 := by decide +kernel

private theorem ok_root_10_5_7_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.l suffix8642 = some suffix8675 := by decide +kernel

private theorem ok_root_10_5_7_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.l T5_7.l.r suffix8675 = some suffix8676 := by decide +kernel

private theorem ok_root_10_5_7_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.l suffix8676 = some suffix8709 := by decide +kernel

private theorem ok_root_10_5_7_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.l T4_5.r.r T5_7.l.r suffix8709 = some suffix8710 := by decide +kernel

private theorem ok_root_10_5_7_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.l suffix8710 = some suffix8743 := by decide +kernel

private theorem ok_root_10_5_7_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.l T5_7.l.r suffix8743 = some suffix8776 := by decide +kernel

private theorem ok_root_10_5_7_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.l suffix8776 = some suffix8809 := by decide +kernel

private theorem ok_root_10_5_7_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.l.r T4_5.r.r T5_7.l.r suffix8809 = some suffix8842 := by decide +kernel

private theorem ok_root_10_5_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_7.l suffix8242 = some suffix8842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.l T4_5.r T5_7.l suffix8243 = some suffix8842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8571)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
            · exact ok_root_10_5_7_b18_b0
            · exact ok_root_10_5_7_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
            · exact ok_root_10_5_7_b18_b2
            · exact ok_root_10_5_7_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8280)
            · exact ok_root_10_5_7_b18_b4
            · exact ok_root_10_5_7_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8314)
            · exact ok_root_10_5_7_b18_b6
            · exact ok_root_10_5_7_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
            · exact ok_root_10_5_7_b18_b8
            · exact ok_root_10_5_7_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8411)
            · exact ok_root_10_5_7_b18_b10
            · exact ok_root_10_5_7_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
            · exact ok_root_10_5_7_b18_b12
            · exact ok_root_10_5_7_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_10_5_7_b18_b14
            · exact ok_root_10_5_7_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8572)
            · exact ok_root_10_5_7_b18_b16
            · exact ok_root_10_5_7_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_10_5_7_b18_b18
            · exact ok_root_10_5_7_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8608)
            · exact ok_root_10_5_7_b18_b20
            · exact ok_root_10_5_7_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8641)
            · exact ok_root_10_5_7_b18_b22
            · exact ok_root_10_5_7_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
            · exact ok_root_10_5_7_b18_b24
            · exact ok_root_10_5_7_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8709)
            · exact ok_root_10_5_7_b18_b26
            · exact ok_root_10_5_7_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8743)
            · exact ok_root_10_5_7_b18_b28
            · exact ok_root_10_5_7_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
            · exact ok_root_10_5_7_b18_b30
            · exact ok_root_10_5_7_b18_b31

private theorem ok_root_10_5_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_5.r T5_7.r suffix8842 = some suffix8851 := by decide +kernel

private theorem ok_root_10_5_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_5.l T5_7.l suffix8851 = some suffix8987 := by decide +kernel

private theorem ok_root_10_5_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_5.l T5_7.r suffix8987 = some suffix8988 := by decide +kernel

private theorem ok_root_10_5_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.l T5_7.l.l suffix8989 = some suffix9020 := by decide +kernel

private theorem ok_root_10_5_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.l T5_7.l.r suffix9020 = some suffix9021 := by decide +kernel

private theorem ok_root_10_5_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.r T5_7.l.l suffix9021 = some suffix9051 := by decide +kernel

private theorem ok_root_10_5_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.r.l T4_5.r.r T5_7.l.r suffix9051 = some suffix9052 := by decide +kernel

private theorem ok_root_10_5_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.l T5_7.l.l suffix9052 = some suffix9053 := by decide +kernel

private theorem ok_root_10_5_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.l T5_7.l.r suffix9053 = some suffix9053 := by decide +kernel

private theorem ok_root_10_5_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.r T5_7.l.l suffix9053 = some suffix9054 := by decide +kernel

private theorem ok_root_10_5_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.l T3_10.r.r T4_5.r.r T5_7.l.r suffix9054 = some suffix9054 := by decide +kernel

private theorem ok_root_10_5_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.l T5_7.l.l suffix9054 = some suffix9087 := by decide +kernel

private theorem ok_root_10_5_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.l T5_7.l.r suffix9087 = some suffix9115 := by decide +kernel

private theorem ok_root_10_5_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.r T5_7.l.l suffix9115 = some suffix9148 := by decide +kernel

private theorem ok_root_10_5_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.r.l T4_5.r.r T5_7.l.r suffix9148 = some suffix9179 := by decide +kernel

private theorem ok_root_10_5_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.l T5_7.l.l suffix9179 = some suffix9180 := by decide +kernel

private theorem ok_root_10_5_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.l T5_7.l.r suffix9180 = some suffix9181 := by decide +kernel

private theorem ok_root_10_5_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.r T5_7.l.l suffix9181 = some suffix9182 := by decide +kernel

private theorem ok_root_10_5_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.l.r T3_10.r.r T4_5.r.r T5_7.l.r suffix9182 = some suffix9183 := by decide +kernel

private theorem ok_root_10_5_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.l T5_7.l.l suffix9183 = some suffix9216 := by decide +kernel

private theorem ok_root_10_5_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.l T5_7.l.r suffix9216 = some suffix9217 := by decide +kernel

private theorem ok_root_10_5_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.r T5_7.l.l suffix9217 = some suffix9248 := by decide +kernel

private theorem ok_root_10_5_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.r.l T4_5.r.r T5_7.l.r suffix9248 = some suffix9249 := by decide +kernel

private theorem ok_root_10_5_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.l T5_7.l.l suffix9249 = some suffix9250 := by decide +kernel

private theorem ok_root_10_5_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.l T5_7.l.r suffix9250 = some suffix9251 := by decide +kernel

private theorem ok_root_10_5_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.r T5_7.l.l suffix9251 = some suffix9252 := by decide +kernel

private theorem ok_root_10_5_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.l T3_10.r.r T4_5.r.r T5_7.l.r suffix9252 = some suffix9253 := by decide +kernel

private theorem ok_root_10_5_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.l T5_7.l.l suffix9253 = some suffix9286 := by decide +kernel

private theorem ok_root_10_5_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.l T5_7.l.r suffix9286 = some suffix9319 := by decide +kernel

private theorem ok_root_10_5_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.r T5_7.l.l suffix9319 = some suffix9352 := by decide +kernel

private theorem ok_root_10_5_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.r.l T4_5.r.r T5_7.l.r suffix9352 = some suffix9385 := by decide +kernel

private theorem ok_root_10_5_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.l T5_7.l.l suffix9385 = some suffix9386 := by decide +kernel

private theorem ok_root_10_5_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.l T5_7.l.r suffix9386 = some suffix9387 := by decide +kernel

private theorem ok_root_10_5_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.r T5_7.l.l suffix9387 = some suffix9388 := by decide +kernel

private theorem ok_root_10_5_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.l.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.l.r T3_10.r.r T4_5.r.r T5_7.l.r suffix9388 = some suffix9389 := by decide +kernel

private theorem ok_root_10_5_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_5.r T5_7.l suffix8988 = some suffix9389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.l T3_10.r T4_5.r T5_7.l suffix8989 = some suffix9389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_10_5_7_b22_b0
            · exact ok_root_10_5_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9051)
            · exact ok_root_10_5_7_b22_b2
            · exact ok_root_10_5_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9053)
            · exact ok_root_10_5_7_b22_b4
            · exact ok_root_10_5_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9054)
            · exact ok_root_10_5_7_b22_b6
            · exact ok_root_10_5_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
            · exact ok_root_10_5_7_b22_b8
            · exact ok_root_10_5_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9148)
            · exact ok_root_10_5_7_b22_b10
            · exact ok_root_10_5_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
            · exact ok_root_10_5_7_b22_b12
            · exact ok_root_10_5_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9182)
            · exact ok_root_10_5_7_b22_b14
            · exact ok_root_10_5_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
            · exact ok_root_10_5_7_b22_b16
            · exact ok_root_10_5_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9248)
            · exact ok_root_10_5_7_b22_b18
            · exact ok_root_10_5_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_10_5_7_b22_b20
            · exact ok_root_10_5_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_10_5_7_b22_b22
            · exact ok_root_10_5_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9286)
            · exact ok_root_10_5_7_b22_b24
            · exact ok_root_10_5_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
            · exact ok_root_10_5_7_b22_b26
            · exact ok_root_10_5_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
            · exact ok_root_10_5_7_b22_b28
            · exact ok_root_10_5_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
            · exact ok_root_10_5_7_b22_b30
            · exact ok_root_10_5_7_b22_b31

private theorem ok_root_10_5_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_5.r T5_7.r suffix9389 = some suffix9396 := by decide +kernel

private theorem ok_root_10_5_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_5.l T5_7.l suffix9396 = some suffix9633 := by decide +kernel

private theorem ok_root_10_5_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_5.l T5_7.r suffix9633 = some suffix9639 := by decide +kernel

private theorem ok_root_10_5_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix9640 = some suffix9673 := by decide +kernel

private theorem ok_root_10_5_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix9673 = some suffix9703 := by decide +kernel

private theorem ok_root_10_5_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix9703 = some suffix9736 := by decide +kernel

private theorem ok_root_10_5_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix9736 = some suffix9769 := by decide +kernel

private theorem ok_root_10_5_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix9769 = some suffix9802 := by decide +kernel

private theorem ok_root_10_5_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix9802 = some suffix9835 := by decide +kernel

private theorem ok_root_10_5_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix9835 = some suffix9868 := by decide +kernel

private theorem ok_root_10_5_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix9868 = some suffix9901 := by decide +kernel

private theorem ok_root_10_5_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix9901 = some suffix9918 := by decide +kernel

private theorem ok_root_10_5_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix9918 = some suffix9926 := by decide +kernel

private theorem ok_root_10_5_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix9926 = some suffix9952 := by decide +kernel

private theorem ok_root_10_5_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix9952 = some suffix9979 := by decide +kernel

private theorem ok_root_10_5_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix9979 = some suffix10008 := by decide +kernel

private theorem ok_root_10_5_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix10008 = some suffix10034 := by decide +kernel

private theorem ok_root_10_5_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix10034 = some suffix10067 := by decide +kernel

private theorem ok_root_10_5_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix10067 = some suffix10100 := by decide +kernel

private theorem ok_root_10_5_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.l suffix10100 = some suffix10133 := by decide +kernel

private theorem ok_root_10_5_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.l T5_7.l.r suffix10133 = some suffix10166 := by decide +kernel

private theorem ok_root_10_5_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.l suffix10166 = some suffix10199 := by decide +kernel

private theorem ok_root_10_5_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_5.r.r T5_7.l.r suffix10199 = some suffix10232 := by decide +kernel

private theorem ok_root_10_5_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.l suffix10232 = some suffix10265 := by decide +kernel

private theorem ok_root_10_5_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.l T5_7.l.r suffix10265 = some suffix10298 := by decide +kernel

private theorem ok_root_10_5_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.l suffix10298 = some suffix10331 := by decide +kernel

private theorem ok_root_10_5_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_5.r.r T5_7.l.r suffix10331 = some suffix10364 := by decide +kernel

private theorem ok_root_10_5_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.l suffix10364 = some suffix10385 := by decide +kernel

private theorem ok_root_10_5_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.l T5_7.l.r suffix10385 = some suffix10404 := by decide +kernel

private theorem ok_root_10_5_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.l suffix10404 = some suffix10405 := by decide +kernel

private theorem ok_root_10_5_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_5.r.r T5_7.l.r suffix10405 = some suffix10433 := by decide +kernel

private theorem ok_root_10_5_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.l suffix10433 = some suffix10466 := by decide +kernel

private theorem ok_root_10_5_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.l T5_7.l.r suffix10466 = some suffix10499 := by decide +kernel

private theorem ok_root_10_5_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.l suffix10499 = some suffix10532 := by decide +kernel

private theorem ok_root_10_5_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_5.r.r T5_7.l.r suffix10532 = some suffix10565 := by decide +kernel

private theorem ok_root_10_5_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_5.r T5_7.l suffix9639 = some suffix10565 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.l T4_5.r T5_7.l suffix9640 = some suffix10565
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10100)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9901)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9673)
            · exact ok_root_10_5_7_b26_b0
            · exact ok_root_10_5_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9736)
            · exact ok_root_10_5_7_b26_b2
            · exact ok_root_10_5_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9802)
            · exact ok_root_10_5_7_b26_b4
            · exact ok_root_10_5_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9868)
            · exact ok_root_10_5_7_b26_b6
            · exact ok_root_10_5_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
            · exact ok_root_10_5_7_b26_b8
            · exact ok_root_10_5_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9952)
            · exact ok_root_10_5_7_b26_b10
            · exact ok_root_10_5_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10008)
            · exact ok_root_10_5_7_b26_b12
            · exact ok_root_10_5_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10067)
            · exact ok_root_10_5_7_b26_b14
            · exact ok_root_10_5_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10364)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10133)
            · exact ok_root_10_5_7_b26_b16
            · exact ok_root_10_5_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10199)
            · exact ok_root_10_5_7_b26_b18
            · exact ok_root_10_5_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
            · exact ok_root_10_5_7_b26_b20
            · exact ok_root_10_5_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10331)
            · exact ok_root_10_5_7_b26_b22
            · exact ok_root_10_5_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
            · exact ok_root_10_5_7_b26_b24
            · exact ok_root_10_5_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
            · exact ok_root_10_5_7_b26_b26
            · exact ok_root_10_5_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10466)
            · exact ok_root_10_5_7_b26_b28
            · exact ok_root_10_5_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10532)
            · exact ok_root_10_5_7_b26_b30
            · exact ok_root_10_5_7_b26_b31

private theorem ok_root_10_5_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_5.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_5.r T5_7.r suffix10565 = some suffix10798 := by decide +kernel

private theorem ok_root_10_5_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_5.l T5_7.l suffix10798 = some suffix10917 := by decide +kernel

private theorem ok_root_10_5_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_5.l T5_7.r suffix10917 = some suffix10920 := by decide +kernel

private theorem ok_root_10_5_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.l suffix10921 = some suffix10954 := by decide +kernel

private theorem ok_root_10_5_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.r suffix10954 = some suffix10984 := by decide +kernel

private theorem ok_root_10_5_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.l suffix10984 = some suffix11017 := by decide +kernel

private theorem ok_root_10_5_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.r suffix11017 = some suffix11050 := by decide +kernel

private theorem ok_root_10_5_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.l suffix11050 = some suffix11051 := by decide +kernel

private theorem ok_root_10_5_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.r suffix11051 = some suffix11052 := by decide +kernel

private theorem ok_root_10_5_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.l suffix11052 = some suffix11053 := by decide +kernel

private theorem ok_root_10_5_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.r suffix11053 = some suffix11054 := by decide +kernel

private theorem ok_root_10_5_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.l suffix11054 = some suffix11080 := by decide +kernel

private theorem ok_root_10_5_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.r suffix11080 = some suffix11097 := by decide +kernel

private theorem ok_root_10_5_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.l suffix11097 = some suffix11130 := by decide +kernel

private theorem ok_root_10_5_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.r suffix11130 = some suffix11160 := by decide +kernel

private theorem ok_root_10_5_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l suffix11160 = some suffix11161 := by decide +kernel

private theorem ok_root_10_5_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r suffix11161 = some suffix11162 := by decide +kernel

private theorem ok_root_10_5_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l suffix11162 = some suffix11163 := by decide +kernel

private theorem ok_root_10_5_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r suffix11163 = some suffix11164 := by decide +kernel

private theorem ok_root_10_5_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.l suffix11164 = some suffix11197 := by decide +kernel

private theorem ok_root_10_5_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_5.r.l T5_7.l.r suffix11197 = some suffix11230 := by decide +kernel

private theorem ok_root_10_5_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.l suffix11230 = some suffix11263 := by decide +kernel

private theorem ok_root_10_5_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_5.r.r T5_7.l.r suffix11263 = some suffix11296 := by decide +kernel

private theorem ok_root_10_5_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.l suffix11296 = some suffix11297 := by decide +kernel

private theorem ok_root_10_5_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_5.r.l T5_7.l.r suffix11297 = some suffix11298 := by decide +kernel

private theorem ok_root_10_5_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.l suffix11298 = some suffix11299 := by decide +kernel

private theorem ok_root_10_5_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_5.r.r T5_7.l.r suffix11299 = some suffix11300 := by decide +kernel

private theorem ok_root_10_5_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.l suffix11300 = some suffix11333 := by decide +kernel

private theorem ok_root_10_5_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_5.r.l T5_7.l.r suffix11333 = some suffix11365 := by decide +kernel

private theorem ok_root_10_5_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.l suffix11365 = some suffix11398 := by decide +kernel

private theorem ok_root_10_5_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_5.r.r T5_7.l.r suffix11398 = some suffix11431 := by decide +kernel

private theorem ok_root_10_5_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.l suffix11431 = some suffix11432 := by decide +kernel

private theorem ok_root_10_5_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_5.r.l T5_7.l.r suffix11432 = some suffix11433 := by decide +kernel

private theorem ok_root_10_5_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.l suffix11433 = some suffix11434 := by decide +kernel

private theorem ok_root_10_5_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_5.r.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_5.r.r T5_7.l.r suffix11434 = some suffix11435 := by decide +kernel

private theorem ok_root_10_5_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_5.r T5_7.l suffix10920 = some suffix11435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.r T4_5.r T5_7.l suffix10921 = some suffix11435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10954)
            · exact ok_root_10_5_7_b30_b0
            · exact ok_root_10_5_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11017)
            · exact ok_root_10_5_7_b30_b2
            · exact ok_root_10_5_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11051)
            · exact ok_root_10_5_7_b30_b4
            · exact ok_root_10_5_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11053)
            · exact ok_root_10_5_7_b30_b6
            · exact ok_root_10_5_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_10_5_7_b30_b8
            · exact ok_root_10_5_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11130)
            · exact ok_root_10_5_7_b30_b10
            · exact ok_root_10_5_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11161)
            · exact ok_root_10_5_7_b30_b12
            · exact ok_root_10_5_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
            · exact ok_root_10_5_7_b30_b14
            · exact ok_root_10_5_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11197)
            · exact ok_root_10_5_7_b30_b16
            · exact ok_root_10_5_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11263)
            · exact ok_root_10_5_7_b30_b18
            · exact ok_root_10_5_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11297)
            · exact ok_root_10_5_7_b30_b20
            · exact ok_root_10_5_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11299)
            · exact ok_root_10_5_7_b30_b22
            · exact ok_root_10_5_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11333)
            · exact ok_root_10_5_7_b30_b24
            · exact ok_root_10_5_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11398)
            · exact ok_root_10_5_7_b30_b26
            · exact ok_root_10_5_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11432)
            · exact ok_root_10_5_7_b30_b28
            · exact ok_root_10_5_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11434)
            · exact ok_root_10_5_7_b30_b30
            · exact ok_root_10_5_7_b30_b31

private theorem ok_root_10_5_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_5.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_5.r T5_7.r suffix11435 = some suffix11567 := by decide +kernel

private theorem ok_root_10_5_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add T5_7.v) T1_8 T2_11 T3_10 T4_5 T5_7 suffix6848 = some suffix11567 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_5 T5_7 suffix6849 = some suffix11567
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7422)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
            · exact ok_root_10_5_7_b0
            · exact ok_root_10_5_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_10_5_7_b2
            · exact ok_root_10_5_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7291)
            · exact ok_root_10_5_7_b4
            · exact ok_root_10_5_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7421)
            · exact ok_root_10_5_7_b6
            · exact ok_root_10_5_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_10_5_7_b8
            · exact ok_root_10_5_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7779)
            · exact ok_root_10_5_7_b10
            · exact ok_root_10_5_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
            · exact ok_root_10_5_7_b12
            · exact ok_root_10_5_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_10_5_7_b14
            · exact ok_root_10_5_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_10_5_7_b16
            · exact ok_root_10_5_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_10_5_7_b18
            · exact ok_root_10_5_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_10_5_7_b20
            · exact ok_root_10_5_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
            · exact ok_root_10_5_7_b22
            · exact ok_root_10_5_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_10_5_7_b24
            · exact ok_root_10_5_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10565)
            · exact ok_root_10_5_7_b26
            · exact ok_root_10_5_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10917)
            · exact ok_root_10_5_7_b28
            · exact ok_root_10_5_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11435)
            · exact ok_root_10_5_7_b30
            · exact ok_root_10_5_7_b31

private theorem ok_root_10_5_8 : run_root_10_5 T5_8 suffix11567 = some suffix11570 := by decide +kernel

private theorem ok_root_10_5_9 : run_root_10_5 T5_9 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_5_10 : run_root_10_5 T5_10 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_5_11 : run_root_10_5 T5_11 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix884 = some suffix11570 := by
  have h12 : allH [] run_root_10_5 suffix11570 = some suffix11570 := rfl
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

private noncomputable def run_root_10_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add v.v) T1_8 T2_11 T3_10 T4_6 v

private theorem ok_root_10_6_0 : run_root_10_6 T5_0 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_6_1 : run_root_10_6 T5_1 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_6_2 : run_root_10_6 T5_2 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_6_3 : run_root_10_6 T5_3 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_6_4 : run_root_10_6 T5_4 suffix11570 = some suffix11570 := by decide +kernel

private theorem ok_root_10_6_5 : run_root_10_6 T5_5 suffix11570 = some suffix11571 := by decide +kernel

private theorem ok_root_10_6_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.l suffix11572 = some suffix11579 := by decide +kernel

private theorem ok_root_10_6_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_6.r suffix11579 = some suffix11740 := by decide +kernel

private theorem ok_root_10_6_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.l suffix11740 = some suffix11740 := by decide +kernel

private theorem ok_root_10_6_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_6.r suffix11740 = some suffix11741 := by decide +kernel

private theorem ok_root_10_6_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.l suffix11741 = some suffix11745 := by decide +kernel

private theorem ok_root_10_6_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_6.r suffix11745 = some suffix11832 := by decide +kernel

private theorem ok_root_10_6_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.l suffix11832 = some suffix11832 := by decide +kernel

private theorem ok_root_10_6_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_6.r suffix11832 = some suffix11833 := by decide +kernel

private theorem ok_root_10_6_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.l suffix11833 = some suffix11834 := by decide +kernel

private theorem ok_root_10_6_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_6.r suffix11834 = some suffix11889 := by decide +kernel

private theorem ok_root_10_6_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.l suffix11889 = some suffix11889 := by decide +kernel

private theorem ok_root_10_6_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_6.r suffix11889 = some suffix11890 := by decide +kernel

private theorem ok_root_10_6_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.l suffix11890 = some suffix11891 := by decide +kernel

private theorem ok_root_10_6_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_6.r suffix11891 = some suffix11937 := by decide +kernel

private theorem ok_root_10_6_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.l suffix11937 = some suffix11937 := by decide +kernel

private theorem ok_root_10_6_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_6.r suffix11937 = some suffix11938 := by decide +kernel

private theorem ok_root_10_6_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.l suffix11938 = some suffix11939 := by decide +kernel

private theorem ok_root_10_6_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_6.r suffix11939 = some suffix12104 := by decide +kernel

private theorem ok_root_10_6_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.l suffix12104 = some suffix12104 := by decide +kernel

private theorem ok_root_10_6_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_6.r suffix12104 = some suffix12105 := by decide +kernel

private theorem ok_root_10_6_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.l suffix12105 = some suffix12106 := by decide +kernel

private theorem ok_root_10_6_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_6.r suffix12106 = some suffix12240 := by decide +kernel

private theorem ok_root_10_6_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.l suffix12240 = some suffix12240 := by decide +kernel

private theorem ok_root_10_6_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_6.r suffix12240 = some suffix12241 := by decide +kernel

private theorem ok_root_10_6_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.l suffix12241 = some suffix12241 := by decide +kernel

private theorem ok_root_10_6_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_6.r suffix12241 = some suffix12320 := by decide +kernel

private theorem ok_root_10_6_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.l suffix12320 = some suffix12320 := by decide +kernel

private theorem ok_root_10_6_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_6.r suffix12320 = some suffix12321 := by decide +kernel

private theorem ok_root_10_6_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.l suffix12321 = some suffix12322 := by decide +kernel

private theorem ok_root_10_6_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_6.r suffix12322 = some suffix12407 := by decide +kernel

private theorem ok_root_10_6_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.l suffix12407 = some suffix12407 := by decide +kernel

private theorem ok_root_10_6_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_6.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_6.r suffix12407 = some suffix12408 := by decide +kernel

private theorem ok_root_10_6_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_6.v) T1_8 T2_11 T3_10 T4_6 T5_6 suffix11571 = some suffix12408 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_6 T5_6 suffix11572 = some suffix12408
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11833)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
            · exact ok_root_10_6_6_b0
            · exact ok_root_10_6_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11740)
            · exact ok_root_10_6_6_b2
            · exact ok_root_10_6_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11745)
            · exact ok_root_10_6_6_b4
            · exact ok_root_10_6_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
            · exact ok_root_10_6_6_b6
            · exact ok_root_10_6_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11834)
            · exact ok_root_10_6_6_b8
            · exact ok_root_10_6_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11889)
            · exact ok_root_10_6_6_b10
            · exact ok_root_10_6_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11891)
            · exact ok_root_10_6_6_b12
            · exact ok_root_10_6_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11937)
            · exact ok_root_10_6_6_b14
            · exact ok_root_10_6_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11939)
            · exact ok_root_10_6_6_b16
            · exact ok_root_10_6_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12104)
            · exact ok_root_10_6_6_b18
            · exact ok_root_10_6_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
            · exact ok_root_10_6_6_b20
            · exact ok_root_10_6_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
            · exact ok_root_10_6_6_b22
            · exact ok_root_10_6_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
            · exact ok_root_10_6_6_b24
            · exact ok_root_10_6_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12320)
            · exact ok_root_10_6_6_b26
            · exact ok_root_10_6_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12322)
            · exact ok_root_10_6_6_b28
            · exact ok_root_10_6_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12407)
            · exact ok_root_10_6_6_b30
            · exact ok_root_10_6_6_b31

private theorem ok_root_10_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.l suffix12409 = some suffix12472 := by decide +kernel

private theorem ok_root_10_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.l T5_7.r suffix12472 = some suffix12473 := by decide +kernel

private theorem ok_root_10_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.l suffix12473 = some suffix12474 := by decide +kernel

private theorem ok_root_10_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.l T4_6.r T5_7.r suffix12474 = some suffix12474 := by decide +kernel

private theorem ok_root_10_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.l suffix12474 = some suffix12514 := by decide +kernel

private theorem ok_root_10_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.l T5_7.r suffix12514 = some suffix12514 := by decide +kernel

private theorem ok_root_10_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.l suffix12514 = some suffix12515 := by decide +kernel

private theorem ok_root_10_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.l T3_10.r T4_6.r T5_7.r suffix12515 = some suffix12515 := by decide +kernel

private theorem ok_root_10_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.l suffix12515 = some suffix12660 := by decide +kernel

private theorem ok_root_10_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.l T5_7.r suffix12660 = some suffix12666 := by decide +kernel

private theorem ok_root_10_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.l suffix12666 = some suffix12667 := by decide +kernel

private theorem ok_root_10_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.l T4_6.r T5_7.r suffix12667 = some suffix12668 := by decide +kernel

private theorem ok_root_10_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.l suffix12668 = some suffix12780 := by decide +kernel

private theorem ok_root_10_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.l T5_7.r suffix12780 = some suffix12784 := by decide +kernel

private theorem ok_root_10_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.l suffix12784 = some suffix12785 := by decide +kernel

private theorem ok_root_10_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.l T2_11.r T3_10.r T4_6.r T5_7.r suffix12785 = some suffix12786 := by decide +kernel

private theorem ok_root_10_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.l suffix12786 = some suffix12983 := by decide +kernel

private theorem ok_root_10_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.l T5_7.r suffix12983 = some suffix12986 := by decide +kernel

private theorem ok_root_10_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.l suffix12986 = some suffix12987 := by decide +kernel

private theorem ok_root_10_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.l T4_6.r T5_7.r suffix12987 = some suffix12987 := by decide +kernel

private theorem ok_root_10_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.l suffix12987 = some suffix13138 := by decide +kernel

private theorem ok_root_10_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.l T5_7.r suffix13138 = some suffix13142 := by decide +kernel

private theorem ok_root_10_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.l suffix13142 = some suffix13143 := by decide +kernel

private theorem ok_root_10_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.l T3_10.r T4_6.r T5_7.r suffix13143 = some suffix13143 := by decide +kernel

private theorem ok_root_10_6_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l suffix13144 = some suffix13177 := by decide +kernel

private theorem ok_root_10_6_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r suffix13177 = some suffix13203 := by decide +kernel

private theorem ok_root_10_6_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l suffix13203 = some suffix13204 := by decide +kernel

private theorem ok_root_10_6_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r suffix13204 = some suffix13205 := by decide +kernel

private theorem ok_root_10_6_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l suffix13205 = some suffix13238 := by decide +kernel

private theorem ok_root_10_6_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r suffix13238 = some suffix13271 := by decide +kernel

private theorem ok_root_10_6_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l suffix13271 = some suffix13272 := by decide +kernel

private theorem ok_root_10_6_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r suffix13272 = some suffix13288 := by decide +kernel

private theorem ok_root_10_6_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l suffix13288 = some suffix13289 := by decide +kernel

private theorem ok_root_10_6_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r suffix13289 = some suffix13310 := by decide +kernel

private theorem ok_root_10_6_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l suffix13310 = some suffix13311 := by decide +kernel

private theorem ok_root_10_6_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r suffix13311 = some suffix13312 := by decide +kernel

private theorem ok_root_10_6_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l suffix13312 = some suffix13345 := by decide +kernel

private theorem ok_root_10_6_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r suffix13345 = some suffix13378 := by decide +kernel

private theorem ok_root_10_6_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l suffix13378 = some suffix13379 := by decide +kernel

private theorem ok_root_10_6_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r suffix13379 = some suffix13380 := by decide +kernel

private theorem ok_root_10_6_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.l suffix13380 = some suffix13406 := by decide +kernel

private theorem ok_root_10_6_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.l T5_7.l.r suffix13406 = some suffix13430 := by decide +kernel

private theorem ok_root_10_6_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.l suffix13430 = some suffix13431 := by decide +kernel

private theorem ok_root_10_6_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.l T4_6.l.r T5_7.l.r suffix13431 = some suffix13432 := by decide +kernel

private theorem ok_root_10_6_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.l suffix13432 = some suffix13465 := by decide +kernel

private theorem ok_root_10_6_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.l T5_7.l.r suffix13465 = some suffix13498 := by decide +kernel

private theorem ok_root_10_6_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.l suffix13498 = some suffix13499 := by decide +kernel

private theorem ok_root_10_6_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.l.r T4_6.l.r T5_7.l.r suffix13499 = some suffix13514 := by decide +kernel

private theorem ok_root_10_6_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.l suffix13514 = some suffix13515 := by decide +kernel

private theorem ok_root_10_6_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.l T5_7.l.r suffix13515 = some suffix13536 := by decide +kernel

private theorem ok_root_10_6_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.l suffix13536 = some suffix13537 := by decide +kernel

private theorem ok_root_10_6_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.l T4_6.l.r T5_7.l.r suffix13537 = some suffix13538 := by decide +kernel

private theorem ok_root_10_6_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.l suffix13538 = some suffix13569 := by decide +kernel

private theorem ok_root_10_6_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.l T5_7.l.r suffix13569 = some suffix13602 := by decide +kernel

private theorem ok_root_10_6_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.l suffix13602 = some suffix13603 := by decide +kernel

private theorem ok_root_10_6_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.l.r T4_6.l.r T5_7.l.r suffix13603 = some suffix13604 := by decide +kernel

private theorem ok_root_10_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.l suffix13143 = some suffix13604 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.l suffix13144 = some suffix13604
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13380)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13177)
            · exact ok_root_10_6_7_b24_b0
            · exact ok_root_10_6_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13204)
            · exact ok_root_10_6_7_b24_b2
            · exact ok_root_10_6_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13238)
            · exact ok_root_10_6_7_b24_b4
            · exact ok_root_10_6_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13272)
            · exact ok_root_10_6_7_b24_b6
            · exact ok_root_10_6_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13289)
            · exact ok_root_10_6_7_b24_b8
            · exact ok_root_10_6_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13311)
            · exact ok_root_10_6_7_b24_b10
            · exact ok_root_10_6_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13345)
            · exact ok_root_10_6_7_b24_b12
            · exact ok_root_10_6_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13379)
            · exact ok_root_10_6_7_b24_b14
            · exact ok_root_10_6_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13514)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13406)
            · exact ok_root_10_6_7_b24_b16
            · exact ok_root_10_6_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13431)
            · exact ok_root_10_6_7_b24_b18
            · exact ok_root_10_6_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13465)
            · exact ok_root_10_6_7_b24_b20
            · exact ok_root_10_6_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13499)
            · exact ok_root_10_6_7_b24_b22
            · exact ok_root_10_6_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13515)
            · exact ok_root_10_6_7_b24_b24
            · exact ok_root_10_6_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13537)
            · exact ok_root_10_6_7_b24_b26
            · exact ok_root_10_6_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13569)
            · exact ok_root_10_6_7_b24_b28
            · exact ok_root_10_6_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13603)
            · exact ok_root_10_6_7_b24_b30
            · exact ok_root_10_6_7_b24_b31

private theorem ok_root_10_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.l T5_7.r suffix13604 = some suffix13709 := by decide +kernel

private theorem ok_root_10_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.l suffix13709 = some suffix13710 := by decide +kernel

private theorem ok_root_10_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.l.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.l T4_6.r T5_7.r suffix13710 = some suffix13711 := by decide +kernel

private theorem ok_root_10_6_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l suffix13712 = some suffix13745 := by decide +kernel

private theorem ok_root_10_6_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r suffix13745 = some suffix13778 := by decide +kernel

private theorem ok_root_10_6_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l suffix13778 = some suffix13811 := by decide +kernel

private theorem ok_root_10_6_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r suffix13811 = some suffix13833 := by decide +kernel

private theorem ok_root_10_6_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l suffix13833 = some suffix13834 := by decide +kernel

private theorem ok_root_10_6_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r suffix13834 = some suffix13835 := by decide +kernel

private theorem ok_root_10_6_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l suffix13835 = some suffix13836 := by decide +kernel

private theorem ok_root_10_6_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r suffix13836 = some suffix13837 := by decide +kernel

private theorem ok_root_10_6_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l suffix13837 = some suffix13869 := by decide +kernel

private theorem ok_root_10_6_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r suffix13869 = some suffix13902 := by decide +kernel

private theorem ok_root_10_6_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l suffix13902 = some suffix13925 := by decide +kernel

private theorem ok_root_10_6_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r suffix13925 = some suffix13954 := by decide +kernel

private theorem ok_root_10_6_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l suffix13954 = some suffix13955 := by decide +kernel

private theorem ok_root_10_6_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r suffix13955 = some suffix13956 := by decide +kernel

private theorem ok_root_10_6_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l suffix13956 = some suffix13957 := by decide +kernel

private theorem ok_root_10_6_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.l T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r suffix13957 = some suffix13958 := by decide +kernel

private theorem ok_root_10_6_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.l suffix13958 = some suffix13991 := by decide +kernel

private theorem ok_root_10_6_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.l T5_7.l.r suffix13991 = some suffix14024 := by decide +kernel

private theorem ok_root_10_6_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.l suffix14024 = some suffix14025 := by decide +kernel

private theorem ok_root_10_6_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.l T4_6.l.r T5_7.l.r suffix14025 = some suffix14052 := by decide +kernel

private theorem ok_root_10_6_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.l suffix14052 = some suffix14053 := by decide +kernel

private theorem ok_root_10_6_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.l T5_7.l.r suffix14053 = some suffix14054 := by decide +kernel

private theorem ok_root_10_6_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.l suffix14054 = some suffix14055 := by decide +kernel

private theorem ok_root_10_6_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.l.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.l T3_10.r.r T4_6.l.r T5_7.l.r suffix14055 = some suffix14056 := by decide +kernel

private theorem ok_root_10_6_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.l suffix14056 = some suffix14089 := by decide +kernel

private theorem ok_root_10_6_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.l T5_7.l.r suffix14089 = some suffix14122 := by decide +kernel

private theorem ok_root_10_6_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.l suffix14122 = some suffix14123 := by decide +kernel

private theorem ok_root_10_6_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.l T4_6.l.r T5_7.l.r suffix14123 = some suffix14124 := by decide +kernel

private theorem ok_root_10_6_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.l suffix14124 = some suffix14125 := by decide +kernel

private theorem ok_root_10_6_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.l T5_7.l.r suffix14125 = some suffix14126 := by decide +kernel

private theorem ok_root_10_6_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.l suffix14126 = some suffix14127 := by decide +kernel

private theorem ok_root_10_6_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_11.r.r.v).add T3_10.r.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_8.r.r T2_11.r.r T3_10.r.r T4_6.l.r T5_7.l.r suffix14127 = some suffix14128 := by decide +kernel

private theorem ok_root_10_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.l suffix13711 = some suffix14128 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.l suffix13712 = some suffix14128
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13958)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13745)
            · exact ok_root_10_6_7_b28_b0
            · exact ok_root_10_6_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13811)
            · exact ok_root_10_6_7_b28_b2
            · exact ok_root_10_6_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
            · exact ok_root_10_6_7_b28_b4
            · exact ok_root_10_6_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13836)
            · exact ok_root_10_6_7_b28_b6
            · exact ok_root_10_6_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13869)
            · exact ok_root_10_6_7_b28_b8
            · exact ok_root_10_6_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13925)
            · exact ok_root_10_6_7_b28_b10
            · exact ok_root_10_6_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13955)
            · exact ok_root_10_6_7_b28_b12
            · exact ok_root_10_6_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13957)
            · exact ok_root_10_6_7_b28_b14
            · exact ok_root_10_6_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14056)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13991)
            · exact ok_root_10_6_7_b28_b16
            · exact ok_root_10_6_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14025)
            · exact ok_root_10_6_7_b28_b18
            · exact ok_root_10_6_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14053)
            · exact ok_root_10_6_7_b28_b20
            · exact ok_root_10_6_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14055)
            · exact ok_root_10_6_7_b28_b22
            · exact ok_root_10_6_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14089)
            · exact ok_root_10_6_7_b28_b24
            · exact ok_root_10_6_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14123)
            · exact ok_root_10_6_7_b28_b26
            · exact ok_root_10_6_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14125)
            · exact ok_root_10_6_7_b28_b28
            · exact ok_root_10_6_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14127)
            · exact ok_root_10_6_7_b28_b30
            · exact ok_root_10_6_7_b28_b31

private theorem ok_root_10_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.l.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.l T5_7.r suffix14128 = some suffix14261 := by decide +kernel

private theorem ok_root_10_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.l.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.l suffix14261 = some suffix14262 := by decide +kernel

private theorem ok_root_10_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_10.r.v).add T4_6.r.v).add T5_7.r.v) T1_8.r T2_11.r T3_10.r T4_6.r T5_7.r suffix14262 = some suffix14266 := by decide +kernel

private theorem ok_root_10_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_6.v).add T5_7.v) T1_8 T2_11 T3_10 T4_6 T5_7 suffix12408 = some suffix14266 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_11 T3_10 T4_6 T5_7 suffix12409 = some suffix14266
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12472)
            · exact ok_root_10_6_7_b0
            · exact ok_root_10_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12474)
            · exact ok_root_10_6_7_b2
            · exact ok_root_10_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12514)
            · exact ok_root_10_6_7_b4
            · exact ok_root_10_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12515)
            · exact ok_root_10_6_7_b6
            · exact ok_root_10_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12660)
            · exact ok_root_10_6_7_b8
            · exact ok_root_10_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12667)
            · exact ok_root_10_6_7_b10
            · exact ok_root_10_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12780)
            · exact ok_root_10_6_7_b12
            · exact ok_root_10_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12785)
            · exact ok_root_10_6_7_b14
            · exact ok_root_10_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12983)
            · exact ok_root_10_6_7_b16
            · exact ok_root_10_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12987)
            · exact ok_root_10_6_7_b18
            · exact ok_root_10_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13138)
            · exact ok_root_10_6_7_b20
            · exact ok_root_10_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13143)
            · exact ok_root_10_6_7_b22
            · exact ok_root_10_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13604)
            · exact ok_root_10_6_7_b24
            · exact ok_root_10_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13710)
            · exact ok_root_10_6_7_b26
            · exact ok_root_10_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14128)
            · exact ok_root_10_6_7_b28
            · exact ok_root_10_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14262)
            · exact ok_root_10_6_7_b30
            · exact ok_root_10_6_7_b31

private theorem ok_root_10_6_8 : run_root_10_6 T5_8 suffix14266 = some suffix14269 := by decide +kernel

private theorem ok_root_10_6_9 : run_root_10_6 T5_9 suffix14269 = some suffix14269 := by decide +kernel

private theorem ok_root_10_6_10 : run_root_10_6 T5_10 suffix14269 = some suffix14269 := by decide +kernel

private theorem ok_root_10_6_11 : run_root_10_6 T5_11 suffix14269 = some suffix14269 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix11570 = some suffix14269 := by
  have h12 : allH [] run_root_10_6 suffix14269 = some suffix14269 := rfl
  have h11 := prepend (f := run_root_10_6) ok_root_10_6_11 h12
  have h10 := prepend (f := run_root_10_6) ok_root_10_6_10 h11
  have h9 := prepend (f := run_root_10_6) ok_root_10_6_9 h10
  have h8 := prepend (f := run_root_10_6) ok_root_10_6_8 h9
  have h7 := prepend (f := run_root_10_6) ok_root_10_6_7 h8
  have h6 := prepend (f := run_root_10_6) ok_root_10_6_6 h7
  have h5 := prepend (f := run_root_10_6) ok_root_10_6_5 h6
  have h4 := prepend (f := run_root_10_6) ok_root_10_6_4 h5
  have h3 := prepend (f := run_root_10_6) ok_root_10_6_3 h4
  have h2 := prepend (f := run_root_10_6) ok_root_10_6_2 h3
  have h1 := prepend (f := run_root_10_6) ok_root_10_6_1 h2
  have h0 := prepend (f := run_root_10_6) ok_root_10_6_0 h1
  exact h0

private theorem ok_root_10_7 : run_root_10 T4_7 suffix14269 = some suffix14271 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix14271 = some suffix14271 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix14271 = some suffix14271 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix14271 = some suffix14271 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14271 = some suffix14271 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix812 = some suffix14271 := by
  have h12 : allH [] run_root_10 suffix14271 = some suffix14271 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix14271 = some suffix14320 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_8.v).add T2_11.v) T1_8 T2_11 L3 L4 L5 suffix0 = some suffix14320 := by
  have h12 : allH [] run_root suffix14320 = some suffix14320 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_8_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_8 T2_11 L3 L4 L5 hs_8_11 = true := by
  rw [Replay08_11.original]
  exact Replay08_11.checked
#print axioms sub2_8_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_8_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
