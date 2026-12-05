import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_7.v).add v.v) T1_6 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_1.v).add v.v) T1_6 T2_7 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix46 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix46 = some suffix54 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix54 = some suffix58 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix58 = some suffix60 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix60 = some suffix61 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix61 = some suffix61 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix61 = some suffix63 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix63 = some suffix196 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix196 = some suffix396 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix396 = some suffix399 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix43 = some suffix399 := by
  have h12 : allH [] run_root_1 suffix399 = some suffix399 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix399 = some suffix445 := by decide +kernel

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_3.v).add v.v) T1_6 T2_7 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix445 = some suffix445 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix445 = some suffix447 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix447 = some suffix449 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix449 = some suffix451 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix451 = some suffix453 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix453 = some suffix454 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix454 = some suffix454 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix454 = some suffix455 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix455 = some suffix465 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix465 = some suffix698 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix698 = some suffix735 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix445 = some suffix736 := by
  have h12 : allH [] run_root_3 suffix736 = some suffix736 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add v.v) T1_6 T2_7 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix736 = some suffix740 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix740 = some suffix746 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix746 = some suffix802 := by decide +kernel

private noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add v.v) T1_6 T2_7 T3_4 T4_9 v

private theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix802 = some suffix802 := by decide +kernel

private theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix802 = some suffix804 := by decide +kernel

private theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.l suffix805 = some suffix906 := by decide +kernel

private theorem ok_root_4_9_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix907 = some suffix908 := by decide +kernel

private theorem ok_root_4_9_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix908 = some suffix909 := by decide +kernel

private theorem ok_root_4_9_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix909 = some suffix942 := by decide +kernel

private theorem ok_root_4_9_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix942 = some suffix971 := by decide +kernel

private theorem ok_root_4_9_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix971 = some suffix983 := by decide +kernel

private theorem ok_root_4_9_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix983 = some suffix986 := by decide +kernel

private theorem ok_root_4_9_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix986 = some suffix1017 := by decide +kernel

private theorem ok_root_4_9_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1017 = some suffix1038 := by decide +kernel

private theorem ok_root_4_9_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1038 = some suffix1039 := by decide +kernel

private theorem ok_root_4_9_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1039 = some suffix1040 := by decide +kernel

private theorem ok_root_4_9_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1040 = some suffix1041 := by decide +kernel

private theorem ok_root_4_9_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1041 = some suffix1064 := by decide +kernel

private theorem ok_root_4_9_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1064 = some suffix1065 := by decide +kernel

private theorem ok_root_4_9_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_4_9_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1066 = some suffix1082 := by decide +kernel

private theorem ok_root_4_9_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1082 = some suffix1101 := by decide +kernel

private theorem ok_root_4_9_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix1101 = some suffix1134 := by decide +kernel

private theorem ok_root_4_9_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix1134 = some suffix1163 := by decide +kernel

private theorem ok_root_4_9_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix1163 = some suffix1196 := by decide +kernel

private theorem ok_root_4_9_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix1196 = some suffix1229 := by decide +kernel

private theorem ok_root_4_9_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix1229 = some suffix1259 := by decide +kernel

private theorem ok_root_4_9_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix1259 = some suffix1285 := by decide +kernel

private theorem ok_root_4_9_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix1285 = some suffix1318 := by decide +kernel

private theorem ok_root_4_9_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1318 = some suffix1351 := by decide +kernel

private theorem ok_root_4_9_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1351 = some suffix1352 := by decide +kernel

private theorem ok_root_4_9_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1352 = some suffix1353 := by decide +kernel

private theorem ok_root_4_9_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1353 = some suffix1386 := by decide +kernel

private theorem ok_root_4_9_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1386 = some suffix1419 := by decide +kernel

private theorem ok_root_4_9_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1419 = some suffix1430 := by decide +kernel

private theorem ok_root_4_9_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1430 = some suffix1448 := by decide +kernel

private theorem ok_root_4_9_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1448 = some suffix1478 := by decide +kernel

private theorem ok_root_4_9_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1478 = some suffix1511 := by decide +kernel

private theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.r suffix906 = some suffix1511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.r suffix907 = some suffix1511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_4_9_8_b1_b0
            · exact ok_root_4_9_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
            · exact ok_root_4_9_8_b1_b2
            · exact ok_root_4_9_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_4_9_8_b1_b4
            · exact ok_root_4_9_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_4_9_8_b1_b6
            · exact ok_root_4_9_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
            · exact ok_root_4_9_8_b1_b8
            · exact ok_root_4_9_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1041)
            · exact ok_root_4_9_8_b1_b10
            · exact ok_root_4_9_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_4_9_8_b1_b12
            · exact ok_root_4_9_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_4_9_8_b1_b14
            · exact ok_root_4_9_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_4_9_8_b1_b16
            · exact ok_root_4_9_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_4_9_8_b1_b18
            · exact ok_root_4_9_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
            · exact ok_root_4_9_8_b1_b20
            · exact ok_root_4_9_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
            · exact ok_root_4_9_8_b1_b22
            · exact ok_root_4_9_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
            · exact ok_root_4_9_8_b1_b24
            · exact ok_root_4_9_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_4_9_8_b1_b26
            · exact ok_root_4_9_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_4_9_8_b1_b28
            · exact ok_root_4_9_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_4_9_8_b1_b30
            · exact ok_root_4_9_8_b1_b31

private theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_8.l suffix1511 = some suffix1620 := by decide +kernel

private theorem ok_root_4_9_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix1621 = some suffix1654 := by decide +kernel

private theorem ok_root_4_9_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix1654 = some suffix1686 := by decide +kernel

private theorem ok_root_4_9_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix1686 = some suffix1712 := by decide +kernel

private theorem ok_root_4_9_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix1712 = some suffix1713 := by decide +kernel

private theorem ok_root_4_9_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix1713 = some suffix1746 := by decide +kernel

private theorem ok_root_4_9_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix1746 = some suffix1777 := by decide +kernel

private theorem ok_root_4_9_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix1777 = some suffix1810 := by decide +kernel

private theorem ok_root_4_9_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix1810 = some suffix1837 := by decide +kernel

private theorem ok_root_4_9_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix1837 = some suffix1838 := by decide +kernel

private theorem ok_root_4_9_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix1838 = some suffix1871 := by decide +kernel

private theorem ok_root_4_9_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix1871 = some suffix1872 := by decide +kernel

private theorem ok_root_4_9_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix1872 = some suffix1873 := by decide +kernel

private theorem ok_root_4_9_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix1873 = some suffix1903 := by decide +kernel

private theorem ok_root_4_9_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix1903 = some suffix1935 := by decide +kernel

private theorem ok_root_4_9_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix1935 = some suffix1965 := by decide +kernel

private theorem ok_root_4_9_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix1965 = some suffix1998 := by decide +kernel

private theorem ok_root_4_9_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix1998 = some suffix2031 := by decide +kernel

private theorem ok_root_4_9_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix2031 = some suffix2064 := by decide +kernel

private theorem ok_root_4_9_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix2064 = some suffix2097 := by decide +kernel

private theorem ok_root_4_9_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix2097 = some suffix2129 := by decide +kernel

private theorem ok_root_4_9_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix2129 = some suffix2162 := by decide +kernel

private theorem ok_root_4_9_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix2162 = some suffix2195 := by decide +kernel

private theorem ok_root_4_9_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix2195 = some suffix2228 := by decide +kernel

private theorem ok_root_4_9_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix2228 = some suffix2261 := by decide +kernel

private theorem ok_root_4_9_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix2261 = some suffix2294 := by decide +kernel

private theorem ok_root_4_9_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix2294 = some suffix2327 := by decide +kernel

private theorem ok_root_4_9_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix2327 = some suffix2360 := by decide +kernel

private theorem ok_root_4_9_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix2360 = some suffix2393 := by decide +kernel

private theorem ok_root_4_9_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix2393 = some suffix2426 := by decide +kernel

private theorem ok_root_4_9_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix2426 = some suffix2459 := by decide +kernel

private theorem ok_root_4_9_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix2459 = some suffix2492 := by decide +kernel

private theorem ok_root_4_9_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix2492 = some suffix2525 := by decide +kernel

private theorem ok_root_4_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_8.r suffix1620 = some suffix2525 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.l T3_4.l T4_9.r T5_8.r suffix1621 = some suffix2525
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_4_9_8_b3_b0
            · exact ok_root_4_9_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
            · exact ok_root_4_9_8_b3_b2
            · exact ok_root_4_9_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1746)
            · exact ok_root_4_9_8_b3_b4
            · exact ok_root_4_9_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_4_9_8_b3_b6
            · exact ok_root_4_9_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1838)
            · exact ok_root_4_9_8_b3_b8
            · exact ok_root_4_9_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_4_9_8_b3_b10
            · exact ok_root_4_9_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
            · exact ok_root_4_9_8_b3_b12
            · exact ok_root_4_9_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1965)
            · exact ok_root_4_9_8_b3_b14
            · exact ok_root_4_9_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_4_9_8_b3_b16
            · exact ok_root_4_9_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_4_9_8_b3_b18
            · exact ok_root_4_9_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
            · exact ok_root_4_9_8_b3_b20
            · exact ok_root_4_9_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2228)
            · exact ok_root_4_9_8_b3_b22
            · exact ok_root_4_9_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_4_9_8_b3_b24
            · exact ok_root_4_9_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
            · exact ok_root_4_9_8_b3_b26
            · exact ok_root_4_9_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
            · exact ok_root_4_9_8_b3_b28
            · exact ok_root_4_9_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_4_9_8_b3_b30
            · exact ok_root_4_9_8_b3_b31

private theorem ok_root_4_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_9.l T5_8.l suffix2525 = some suffix2530 := by decide +kernel

private theorem ok_root_4_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_9.l T5_8.r suffix2530 = some suffix2656 := by decide +kernel

private theorem ok_root_4_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_9.r T5_8.l suffix2656 = some suffix2665 := by decide +kernel

private theorem ok_root_4_9_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix2666 = some suffix2681 := by decide +kernel

private theorem ok_root_4_9_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix2681 = some suffix2690 := by decide +kernel

private theorem ok_root_4_9_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix2690 = some suffix2691 := by decide +kernel

private theorem ok_root_4_9_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix2691 = some suffix2701 := by decide +kernel

private theorem ok_root_4_9_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix2701 = some suffix2701 := by decide +kernel

private theorem ok_root_4_9_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix2701 = some suffix2701 := by decide +kernel

private theorem ok_root_4_9_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix2701 = some suffix2701 := by decide +kernel

private theorem ok_root_4_9_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix2701 = some suffix2701 := by decide +kernel

private theorem ok_root_4_9_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix2701 = some suffix2702 := by decide +kernel

private theorem ok_root_4_9_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix2702 = some suffix2715 := by decide +kernel

private theorem ok_root_4_9_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix2715 = some suffix2716 := by decide +kernel

private theorem ok_root_4_9_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix2716 = some suffix2717 := by decide +kernel

private theorem ok_root_4_9_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix2717 = some suffix2717 := by decide +kernel

private theorem ok_root_4_9_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix2717 = some suffix2717 := by decide +kernel

private theorem ok_root_4_9_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix2717 = some suffix2717 := by decide +kernel

private theorem ok_root_4_9_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix2717 = some suffix2718 := by decide +kernel

private theorem ok_root_4_9_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix2718 = some suffix2751 := by decide +kernel

private theorem ok_root_4_9_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix2751 = some suffix2782 := by decide +kernel

private theorem ok_root_4_9_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix2782 = some suffix2814 := by decide +kernel

private theorem ok_root_4_9_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix2814 = some suffix2846 := by decide +kernel

private theorem ok_root_4_9_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix2846 = some suffix2847 := by decide +kernel

private theorem ok_root_4_9_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_4_9_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix2848 = some suffix2849 := by decide +kernel

private theorem ok_root_4_9_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_4_9_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix2850 = some suffix2881 := by decide +kernel

private theorem ok_root_4_9_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix2881 = some suffix2914 := by decide +kernel

private theorem ok_root_4_9_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix2914 = some suffix2945 := by decide +kernel

private theorem ok_root_4_9_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix2945 = some suffix2978 := by decide +kernel

private theorem ok_root_4_9_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix2978 = some suffix2979 := by decide +kernel

private theorem ok_root_4_9_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_4_9_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_4_9_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix2981 = some suffix2982 := by decide +kernel

private theorem ok_root_4_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_9.r T5_8.r suffix2665 = some suffix2982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.l T3_4.r T4_9.r T5_8.r suffix2666 = some suffix2982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_4_9_8_b7_b0
            · exact ok_root_4_9_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_4_9_8_b7_b2
            · exact ok_root_4_9_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
            · exact ok_root_4_9_8_b7_b4
            · exact ok_root_4_9_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
            · exact ok_root_4_9_8_b7_b6
            · exact ok_root_4_9_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2702)
            · exact ok_root_4_9_8_b7_b8
            · exact ok_root_4_9_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2716)
            · exact ok_root_4_9_8_b7_b10
            · exact ok_root_4_9_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
            · exact ok_root_4_9_8_b7_b12
            · exact ok_root_4_9_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
            · exact ok_root_4_9_8_b7_b14
            · exact ok_root_4_9_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_4_9_8_b7_b16
            · exact ok_root_4_9_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
            · exact ok_root_4_9_8_b7_b18
            · exact ok_root_4_9_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_4_9_8_b7_b20
            · exact ok_root_4_9_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_4_9_8_b7_b22
            · exact ok_root_4_9_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_4_9_8_b7_b24
            · exact ok_root_4_9_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_4_9_8_b7_b26
            · exact ok_root_4_9_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
            · exact ok_root_4_9_8_b7_b28
            · exact ok_root_4_9_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
            · exact ok_root_4_9_8_b7_b30
            · exact ok_root_4_9_8_b7_b31

private theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.l suffix2982 = some suffix2983 := by decide +kernel

private theorem ok_root_4_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.r suffix2983 = some suffix3030 := by decide +kernel

private theorem ok_root_4_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.l suffix3030 = some suffix3031 := by decide +kernel

private theorem ok_root_4_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.r suffix3031 = some suffix3217 := by decide +kernel

private theorem ok_root_4_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.l suffix3217 = some suffix3217 := by decide +kernel

private theorem ok_root_4_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.r suffix3217 = some suffix3230 := by decide +kernel

private theorem ok_root_4_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.l suffix3230 = some suffix3231 := by decide +kernel

private theorem ok_root_4_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.r suffix3231 = some suffix3303 := by decide +kernel

private theorem ok_root_4_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.l suffix3303 = some suffix3405 := by decide +kernel

private theorem ok_root_4_9_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix3406 = some suffix3439 := by decide +kernel

private theorem ok_root_4_9_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix3439 = some suffix3471 := by decide +kernel

private theorem ok_root_4_9_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix3471 = some suffix3504 := by decide +kernel

private theorem ok_root_4_9_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix3504 = some suffix3537 := by decide +kernel

private theorem ok_root_4_9_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix3537 = some suffix3570 := by decide +kernel

private theorem ok_root_4_9_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix3570 = some suffix3603 := by decide +kernel

private theorem ok_root_4_9_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix3603 = some suffix3636 := by decide +kernel

private theorem ok_root_4_9_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix3636 = some suffix3669 := by decide +kernel

private theorem ok_root_4_9_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix3669 = some suffix3670 := by decide +kernel

private theorem ok_root_4_9_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix3670 = some suffix3671 := by decide +kernel

private theorem ok_root_4_9_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix3671 = some suffix3704 := by decide +kernel

private theorem ok_root_4_9_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix3704 = some suffix3737 := by decide +kernel

private theorem ok_root_4_9_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix3737 = some suffix3763 := by decide +kernel

private theorem ok_root_4_9_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix3763 = some suffix3795 := by decide +kernel

private theorem ok_root_4_9_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix3795 = some suffix3828 := by decide +kernel

private theorem ok_root_4_9_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix3828 = some suffix3861 := by decide +kernel

private theorem ok_root_4_9_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix3861 = some suffix3862 := by decide +kernel

private theorem ok_root_4_9_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix3862 = some suffix3863 := by decide +kernel

private theorem ok_root_4_9_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix3863 = some suffix3891 := by decide +kernel

private theorem ok_root_4_9_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix3891 = some suffix3923 := by decide +kernel

private theorem ok_root_4_9_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix3923 = some suffix3924 := by decide +kernel

private theorem ok_root_4_9_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix3924 = some suffix3954 := by decide +kernel

private theorem ok_root_4_9_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix3954 = some suffix3987 := by decide +kernel

private theorem ok_root_4_9_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix3987 = some suffix4020 := by decide +kernel

private theorem ok_root_4_9_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix4020 = some suffix4021 := by decide +kernel

private theorem ok_root_4_9_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix4021 = some suffix4022 := by decide +kernel

private theorem ok_root_4_9_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix4022 = some suffix4046 := by decide +kernel

private theorem ok_root_4_9_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix4046 = some suffix4079 := by decide +kernel

private theorem ok_root_4_9_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix4079 = some suffix4080 := by decide +kernel

private theorem ok_root_4_9_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix4080 = some suffix4113 := by decide +kernel

private theorem ok_root_4_9_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix4113 = some suffix4146 := by decide +kernel

private theorem ok_root_4_9_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix4146 = some suffix4179 := by decide +kernel

private theorem ok_root_4_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.r suffix3405 = some suffix4179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.r suffix3406 = some suffix4179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
            · exact ok_root_4_9_8_b17_b0
            · exact ok_root_4_9_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
            · exact ok_root_4_9_8_b17_b2
            · exact ok_root_4_9_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_4_9_8_b17_b4
            · exact ok_root_4_9_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_4_9_8_b17_b6
            · exact ok_root_4_9_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_9_8_b17_b8
            · exact ok_root_4_9_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_4_9_8_b17_b10
            · exact ok_root_4_9_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
            · exact ok_root_4_9_8_b17_b12
            · exact ok_root_4_9_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_4_9_8_b17_b14
            · exact ok_root_4_9_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_4_9_8_b17_b16
            · exact ok_root_4_9_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_4_9_8_b17_b18
            · exact ok_root_4_9_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
            · exact ok_root_4_9_8_b17_b20
            · exact ok_root_4_9_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_4_9_8_b17_b22
            · exact ok_root_4_9_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_4_9_8_b17_b24
            · exact ok_root_4_9_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_4_9_8_b17_b26
            · exact ok_root_4_9_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
            · exact ok_root_4_9_8_b17_b28
            · exact ok_root_4_9_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_4_9_8_b17_b30
            · exact ok_root_4_9_8_b17_b31

private theorem ok_root_4_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.l suffix4179 = some suffix4258 := by decide +kernel

private theorem ok_root_4_9_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix4259 = some suffix4292 := by decide +kernel

private theorem ok_root_4_9_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix4292 = some suffix4325 := by decide +kernel

private theorem ok_root_4_9_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix4325 = some suffix4354 := by decide +kernel

private theorem ok_root_4_9_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix4354 = some suffix4387 := by decide +kernel

private theorem ok_root_4_9_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix4387 = some suffix4420 := by decide +kernel

private theorem ok_root_4_9_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix4420 = some suffix4453 := by decide +kernel

private theorem ok_root_4_9_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix4453 = some suffix4486 := by decide +kernel

private theorem ok_root_4_9_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix4486 = some suffix4519 := by decide +kernel

private theorem ok_root_4_9_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix4519 = some suffix4552 := by decide +kernel

private theorem ok_root_4_9_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix4552 = some suffix4585 := by decide +kernel

private theorem ok_root_4_9_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix4585 = some suffix4614 := by decide +kernel

private theorem ok_root_4_9_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix4614 = some suffix4647 := by decide +kernel

private theorem ok_root_4_9_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix4647 = some suffix4680 := by decide +kernel

private theorem ok_root_4_9_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix4680 = some suffix4713 := by decide +kernel

private theorem ok_root_4_9_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix4713 = some suffix4746 := by decide +kernel

private theorem ok_root_4_9_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix4746 = some suffix4779 := by decide +kernel

private theorem ok_root_4_9_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix4779 = some suffix4799 := by decide +kernel

private theorem ok_root_4_9_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix4799 = some suffix4832 := by decide +kernel

private theorem ok_root_4_9_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix4832 = some suffix4842 := by decide +kernel

private theorem ok_root_4_9_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix4842 = some suffix4865 := by decide +kernel

private theorem ok_root_4_9_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix4865 = some suffix4898 := by decide +kernel

private theorem ok_root_4_9_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix4898 = some suffix4931 := by decide +kernel

private theorem ok_root_4_9_8_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix4931 = some suffix4955 := by decide +kernel

private theorem ok_root_4_9_8_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix4955 = some suffix4988 := by decide +kernel

private theorem ok_root_4_9_8_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix4988 = some suffix5012 := by decide +kernel

private theorem ok_root_4_9_8_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix5012 = some suffix5045 := by decide +kernel

private theorem ok_root_4_9_8_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix5045 = some suffix5046 := by decide +kernel

private theorem ok_root_4_9_8_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix5046 = some suffix5077 := by decide +kernel

private theorem ok_root_4_9_8_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix5077 = some suffix5110 := by decide +kernel

private theorem ok_root_4_9_8_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix5110 = some suffix5143 := by decide +kernel

private theorem ok_root_4_9_8_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix5143 = some suffix5171 := by decide +kernel

private theorem ok_root_4_9_8_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix5171 = some suffix5204 := by decide +kernel

private theorem ok_root_4_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.r suffix4258 = some suffix5204 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.r suffix4259 = some suffix5204
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_4_9_8_b19_b0
            · exact ok_root_4_9_8_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4354)
            · exact ok_root_4_9_8_b19_b2
            · exact ok_root_4_9_8_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4420)
            · exact ok_root_4_9_8_b19_b4
            · exact ok_root_4_9_8_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4486)
            · exact ok_root_4_9_8_b19_b6
            · exact ok_root_4_9_8_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4552)
            · exact ok_root_4_9_8_b19_b8
            · exact ok_root_4_9_8_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_4_9_8_b19_b10
            · exact ok_root_4_9_8_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
            · exact ok_root_4_9_8_b19_b12
            · exact ok_root_4_9_8_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
            · exact ok_root_4_9_8_b19_b14
            · exact ok_root_4_9_8_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4988)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4799)
            · exact ok_root_4_9_8_b19_b16
            · exact ok_root_4_9_8_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
            · exact ok_root_4_9_8_b19_b18
            · exact ok_root_4_9_8_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_4_9_8_b19_b20
            · exact ok_root_4_9_8_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_4_9_8_b19_b22
            · exact ok_root_4_9_8_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_4_9_8_b19_b24
            · exact ok_root_4_9_8_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
            · exact ok_root_4_9_8_b19_b26
            · exact ok_root_4_9_8_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_4_9_8_b19_b28
            · exact ok_root_4_9_8_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_4_9_8_b19_b30
            · exact ok_root_4_9_8_b19_b31

private theorem ok_root_4_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.l suffix5204 = some suffix5214 := by decide +kernel

private theorem ok_root_4_9_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l suffix5215 = some suffix5216 := by decide +kernel

private theorem ok_root_4_9_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r suffix5216 = some suffix5238 := by decide +kernel

private theorem ok_root_4_9_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l suffix5238 = some suffix5271 := by decide +kernel

private theorem ok_root_4_9_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r suffix5271 = some suffix5304 := by decide +kernel

private theorem ok_root_4_9_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l suffix5304 = some suffix5305 := by decide +kernel

private theorem ok_root_4_9_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r suffix5305 = some suffix5306 := by decide +kernel

private theorem ok_root_4_9_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l suffix5306 = some suffix5307 := by decide +kernel

private theorem ok_root_4_9_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r suffix5307 = some suffix5308 := by decide +kernel

private theorem ok_root_4_9_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l suffix5308 = some suffix5309 := by decide +kernel

private theorem ok_root_4_9_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r suffix5309 = some suffix5327 := by decide +kernel

private theorem ok_root_4_9_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l suffix5327 = some suffix5357 := by decide +kernel

private theorem ok_root_4_9_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r suffix5357 = some suffix5390 := by decide +kernel

private theorem ok_root_4_9_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l suffix5390 = some suffix5390 := by decide +kernel

private theorem ok_root_4_9_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_4_9_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l suffix5391 = some suffix5392 := by decide +kernel

private theorem ok_root_4_9_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r suffix5392 = some suffix5393 := by decide +kernel

private theorem ok_root_4_9_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.l suffix5393 = some suffix5394 := by decide +kernel

private theorem ok_root_4_9_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.l T5_8.r.r suffix5394 = some suffix5395 := by decide +kernel

private theorem ok_root_4_9_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.l suffix5395 = some suffix5427 := by decide +kernel

private theorem ok_root_4_9_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.l.r T5_8.r.r suffix5427 = some suffix5460 := by decide +kernel

private theorem ok_root_4_9_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.l suffix5460 = some suffix5461 := by decide +kernel

private theorem ok_root_4_9_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.l T5_8.r.r suffix5461 = some suffix5462 := by decide +kernel

private theorem ok_root_4_9_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.l suffix5462 = some suffix5463 := by decide +kernel

private theorem ok_root_4_9_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.l.r T5_8.r.r suffix5463 = some suffix5464 := by decide +kernel

private theorem ok_root_4_9_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.l suffix5464 = some suffix5465 := by decide +kernel

private theorem ok_root_4_9_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.l T5_8.r.r suffix5465 = some suffix5466 := by decide +kernel

private theorem ok_root_4_9_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.l suffix5466 = some suffix5497 := by decide +kernel

private theorem ok_root_4_9_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.l.r T5_8.r.r suffix5497 = some suffix5530 := by decide +kernel

private theorem ok_root_4_9_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.l suffix5530 = some suffix5531 := by decide +kernel

private theorem ok_root_4_9_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.l T5_8.r.r suffix5531 = some suffix5532 := by decide +kernel

private theorem ok_root_4_9_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.l suffix5532 = some suffix5533 := by decide +kernel

private theorem ok_root_4_9_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.l.r T5_8.r.r suffix5533 = some suffix5534 := by decide +kernel

private theorem ok_root_4_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.r suffix5214 = some suffix5534 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.l T5_8.r suffix5215 = some suffix5534
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5304)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5216)
            · exact ok_root_4_9_8_b21_b0
            · exact ok_root_4_9_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5271)
            · exact ok_root_4_9_8_b21_b2
            · exact ok_root_4_9_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5305)
            · exact ok_root_4_9_8_b21_b4
            · exact ok_root_4_9_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5307)
            · exact ok_root_4_9_8_b21_b6
            · exact ok_root_4_9_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5309)
            · exact ok_root_4_9_8_b21_b8
            · exact ok_root_4_9_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
            · exact ok_root_4_9_8_b21_b10
            · exact ok_root_4_9_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_4_9_8_b21_b12
            · exact ok_root_4_9_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_4_9_8_b21_b14
            · exact ok_root_4_9_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5394)
            · exact ok_root_4_9_8_b21_b16
            · exact ok_root_4_9_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
            · exact ok_root_4_9_8_b21_b18
            · exact ok_root_4_9_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5461)
            · exact ok_root_4_9_8_b21_b20
            · exact ok_root_4_9_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
            · exact ok_root_4_9_8_b21_b22
            · exact ok_root_4_9_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5465)
            · exact ok_root_4_9_8_b21_b24
            · exact ok_root_4_9_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5497)
            · exact ok_root_4_9_8_b21_b26
            · exact ok_root_4_9_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
            · exact ok_root_4_9_8_b21_b28
            · exact ok_root_4_9_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
            · exact ok_root_4_9_8_b21_b30
            · exact ok_root_4_9_8_b21_b31

private theorem ok_root_4_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.l suffix5534 = some suffix5544 := by decide +kernel

private theorem ok_root_4_9_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix5545 = some suffix5578 := by decide +kernel

private theorem ok_root_4_9_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix5578 = some suffix5611 := by decide +kernel

private theorem ok_root_4_9_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix5611 = some suffix5640 := by decide +kernel

private theorem ok_root_4_9_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix5640 = some suffix5673 := by decide +kernel

private theorem ok_root_4_9_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix5673 = some suffix5674 := by decide +kernel

private theorem ok_root_4_9_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix5674 = some suffix5675 := by decide +kernel

private theorem ok_root_4_9_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix5675 = some suffix5676 := by decide +kernel

private theorem ok_root_4_9_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix5676 = some suffix5677 := by decide +kernel

private theorem ok_root_4_9_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix5677 = some suffix5710 := by decide +kernel

private theorem ok_root_4_9_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix5710 = some suffix5743 := by decide +kernel

private theorem ok_root_4_9_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix5743 = some suffix5776 := by decide +kernel

private theorem ok_root_4_9_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix5776 = some suffix5809 := by decide +kernel

private theorem ok_root_4_9_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix5809 = some suffix5810 := by decide +kernel

private theorem ok_root_4_9_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix5810 = some suffix5811 := by decide +kernel

private theorem ok_root_4_9_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix5811 = some suffix5812 := by decide +kernel

private theorem ok_root_4_9_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix5812 = some suffix5813 := by decide +kernel

private theorem ok_root_4_9_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.l suffix5813 = some suffix5845 := by decide +kernel

private theorem ok_root_4_9_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_8.r.r suffix5845 = some suffix5878 := by decide +kernel

private theorem ok_root_4_9_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.l suffix5878 = some suffix5894 := by decide +kernel

private theorem ok_root_4_9_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_8.r.r suffix5894 = some suffix5924 := by decide +kernel

private theorem ok_root_4_9_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.l suffix5924 = some suffix5925 := by decide +kernel

private theorem ok_root_4_9_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_8.r.r suffix5925 = some suffix5926 := by decide +kernel

private theorem ok_root_4_9_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix5926 = some suffix5927 := by decide +kernel

private theorem ok_root_4_9_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix5927 = some suffix5928 := by decide +kernel

private theorem ok_root_4_9_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix5928 = some suffix5961 := by decide +kernel

private theorem ok_root_4_9_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix5961 = some suffix5994 := by decide +kernel

private theorem ok_root_4_9_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix5994 = some suffix6022 := by decide +kernel

private theorem ok_root_4_9_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix6022 = some suffix6055 := by decide +kernel

private theorem ok_root_4_9_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix6055 = some suffix6056 := by decide +kernel

private theorem ok_root_4_9_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix6056 = some suffix6057 := by decide +kernel

private theorem ok_root_4_9_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix6057 = some suffix6058 := by decide +kernel

private theorem ok_root_4_9_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix6058 = some suffix6059 := by decide +kernel

private theorem ok_root_4_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.r suffix5544 = some suffix6059 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.r suffix5545 = some suffix6059
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_4_9_8_b23_b0
            · exact ok_root_4_9_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5640)
            · exact ok_root_4_9_8_b23_b2
            · exact ok_root_4_9_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
            · exact ok_root_4_9_8_b23_b4
            · exact ok_root_4_9_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
            · exact ok_root_4_9_8_b23_b6
            · exact ok_root_4_9_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
            · exact ok_root_4_9_8_b23_b8
            · exact ok_root_4_9_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
            · exact ok_root_4_9_8_b23_b10
            · exact ok_root_4_9_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
            · exact ok_root_4_9_8_b23_b12
            · exact ok_root_4_9_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
            · exact ok_root_4_9_8_b23_b14
            · exact ok_root_4_9_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_4_9_8_b23_b16
            · exact ok_root_4_9_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
            · exact ok_root_4_9_8_b23_b18
            · exact ok_root_4_9_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_4_9_8_b23_b20
            · exact ok_root_4_9_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
            · exact ok_root_4_9_8_b23_b22
            · exact ok_root_4_9_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_4_9_8_b23_b24
            · exact ok_root_4_9_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_4_9_8_b23_b26
            · exact ok_root_4_9_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6056)
            · exact ok_root_4_9_8_b23_b28
            · exact ok_root_4_9_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6058)
            · exact ok_root_4_9_8_b23_b30
            · exact ok_root_4_9_8_b23_b31

private theorem ok_root_4_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.l suffix6059 = some suffix6060 := by decide +kernel

private theorem ok_root_4_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.r suffix6060 = some suffix6180 := by decide +kernel

private theorem ok_root_4_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.l suffix6180 = some suffix6181 := by decide +kernel

private theorem ok_root_4_9_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix6182 = some suffix6183 := by decide +kernel

private theorem ok_root_4_9_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix6183 = some suffix6216 := by decide +kernel

private theorem ok_root_4_9_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix6216 = some suffix6217 := by decide +kernel

private theorem ok_root_4_9_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix6217 = some suffix6250 := by decide +kernel

private theorem ok_root_4_9_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix6250 = some suffix6251 := by decide +kernel

private theorem ok_root_4_9_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix6251 = some suffix6284 := by decide +kernel

private theorem ok_root_4_9_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix6284 = some suffix6285 := by decide +kernel

private theorem ok_root_4_9_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix6285 = some suffix6318 := by decide +kernel

private theorem ok_root_4_9_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix6318 = some suffix6318 := by decide +kernel

private theorem ok_root_4_9_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix6318 = some suffix6319 := by decide +kernel

private theorem ok_root_4_9_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix6319 = some suffix6319 := by decide +kernel

private theorem ok_root_4_9_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix6319 = some suffix6320 := by decide +kernel

private theorem ok_root_4_9_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix6320 = some suffix6321 := by decide +kernel

private theorem ok_root_4_9_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix6321 = some suffix6322 := by decide +kernel

private theorem ok_root_4_9_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix6322 = some suffix6323 := by decide +kernel

private theorem ok_root_4_9_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix6323 = some suffix6324 := by decide +kernel

private theorem ok_root_4_9_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix6324 = some suffix6325 := by decide +kernel

private theorem ok_root_4_9_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix6325 = some suffix6356 := by decide +kernel

private theorem ok_root_4_9_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix6356 = some suffix6357 := by decide +kernel

private theorem ok_root_4_9_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix6357 = some suffix6382 := by decide +kernel

private theorem ok_root_4_9_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix6382 = some suffix6383 := by decide +kernel

private theorem ok_root_4_9_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix6383 = some suffix6416 := by decide +kernel

private theorem ok_root_4_9_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix6416 = some suffix6417 := by decide +kernel

private theorem ok_root_4_9_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix6417 = some suffix6450 := by decide +kernel

private theorem ok_root_4_9_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix6450 = some suffix6450 := by decide +kernel

private theorem ok_root_4_9_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix6450 = some suffix6451 := by decide +kernel

private theorem ok_root_4_9_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix6451 = some suffix6451 := by decide +kernel

private theorem ok_root_4_9_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix6451 = some suffix6452 := by decide +kernel

private theorem ok_root_4_9_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix6452 = some suffix6453 := by decide +kernel

private theorem ok_root_4_9_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix6453 = some suffix6454 := by decide +kernel

private theorem ok_root_4_9_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix6454 = some suffix6455 := by decide +kernel

private theorem ok_root_4_9_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix6455 = some suffix6456 := by decide +kernel

private theorem ok_root_4_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.r suffix6181 = some suffix6456 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.r suffix6182 = some suffix6456
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6183)
            · exact ok_root_4_9_8_b27_b0
            · exact ok_root_4_9_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_4_9_8_b27_b2
            · exact ok_root_4_9_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
            · exact ok_root_4_9_8_b27_b4
            · exact ok_root_4_9_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6285)
            · exact ok_root_4_9_8_b27_b6
            · exact ok_root_4_9_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
            · exact ok_root_4_9_8_b27_b8
            · exact ok_root_4_9_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_4_9_8_b27_b10
            · exact ok_root_4_9_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
            · exact ok_root_4_9_8_b27_b12
            · exact ok_root_4_9_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_4_9_8_b27_b14
            · exact ok_root_4_9_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
            · exact ok_root_4_9_8_b27_b16
            · exact ok_root_4_9_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
            · exact ok_root_4_9_8_b27_b18
            · exact ok_root_4_9_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
            · exact ok_root_4_9_8_b27_b20
            · exact ok_root_4_9_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_4_9_8_b27_b22
            · exact ok_root_4_9_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
            · exact ok_root_4_9_8_b27_b24
            · exact ok_root_4_9_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
            · exact ok_root_4_9_8_b27_b26
            · exact ok_root_4_9_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
            · exact ok_root_4_9_8_b27_b28
            · exact ok_root_4_9_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_4_9_8_b27_b30
            · exact ok_root_4_9_8_b27_b31

private theorem ok_root_4_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.l suffix6456 = some suffix6457 := by decide +kernel

private theorem ok_root_4_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.r suffix6457 = some suffix6532 := by decide +kernel

private theorem ok_root_4_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.l suffix6532 = some suffix6533 := by decide +kernel

private theorem ok_root_4_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.r suffix6533 = some suffix6690 := by decide +kernel

private theorem ok_root_4_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_8.v) T1_6 T2_7 T3_4 T4_9 T5_8 suffix804 = some suffix6690 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_9 T5_8 suffix805 = some suffix6690
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_4_9_8_b0
            · exact ok_root_4_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_4_9_8_b2
            · exact ok_root_4_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_4_9_8_b4
            · exact ok_root_4_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_4_9_8_b6
            · exact ok_root_4_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
            · exact ok_root_4_9_8_b8
            · exact ok_root_4_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_4_9_8_b10
            · exact ok_root_4_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_4_9_8_b12
            · exact ok_root_4_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_4_9_8_b14
            · exact ok_root_4_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6059)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
            · exact ok_root_4_9_8_b16
            · exact ok_root_4_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_4_9_8_b18
            · exact ok_root_4_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_4_9_8_b20
            · exact ok_root_4_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5544)
            · exact ok_root_4_9_8_b22
            · exact ok_root_4_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6060)
            · exact ok_root_4_9_8_b24
            · exact ok_root_4_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_4_9_8_b26
            · exact ok_root_4_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_4_9_8_b28
            · exact ok_root_4_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_4_9_8_b30
            · exact ok_root_4_9_8_b31

private theorem ok_root_4_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.l suffix6691 = some suffix6807 := by decide +kernel

private theorem ok_root_4_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.r suffix6807 = some suffix6808 := by decide +kernel

private theorem ok_root_4_9_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix6809 = some suffix6810 := by decide +kernel

private theorem ok_root_4_9_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix6810 = some suffix6810 := by decide +kernel

private theorem ok_root_4_9_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix6810 = some suffix6811 := by decide +kernel

private theorem ok_root_4_9_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix6811 = some suffix6811 := by decide +kernel

private theorem ok_root_4_9_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix6811 = some suffix6818 := by decide +kernel

private theorem ok_root_4_9_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix6818 = some suffix6818 := by decide +kernel

private theorem ok_root_4_9_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix6818 = some suffix6819 := by decide +kernel

private theorem ok_root_4_9_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix6819 = some suffix6819 := by decide +kernel

private theorem ok_root_4_9_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix6819 = some suffix6838 := by decide +kernel

private theorem ok_root_4_9_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix6838 = some suffix6839 := by decide +kernel

private theorem ok_root_4_9_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix6839 = some suffix6840 := by decide +kernel

private theorem ok_root_4_9_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix6840 = some suffix6841 := by decide +kernel

private theorem ok_root_4_9_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix6841 = some suffix6858 := by decide +kernel

private theorem ok_root_4_9_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix6858 = some suffix6859 := by decide +kernel

private theorem ok_root_4_9_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix6859 = some suffix6880 := by decide +kernel

private theorem ok_root_4_9_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix6880 = some suffix6881 := by decide +kernel

private theorem ok_root_4_9_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix6881 = some suffix6882 := by decide +kernel

private theorem ok_root_4_9_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix6882 = some suffix6883 := by decide +kernel

private theorem ok_root_4_9_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix6883 = some suffix6884 := by decide +kernel

private theorem ok_root_4_9_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix6884 = some suffix6885 := by decide +kernel

private theorem ok_root_4_9_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix6885 = some suffix6916 := by decide +kernel

private theorem ok_root_4_9_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix6916 = some suffix6917 := by decide +kernel

private theorem ok_root_4_9_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix6917 = some suffix6944 := by decide +kernel

private theorem ok_root_4_9_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix6944 = some suffix6945 := by decide +kernel

private theorem ok_root_4_9_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix6945 = some suffix6978 := by decide +kernel

private theorem ok_root_4_9_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix6978 = some suffix6979 := by decide +kernel

private theorem ok_root_4_9_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix6979 = some suffix7011 := by decide +kernel

private theorem ok_root_4_9_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_4_9_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix7012 = some suffix7045 := by decide +kernel

private theorem ok_root_4_9_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix7045 = some suffix7064 := by decide +kernel

private theorem ok_root_4_9_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix7064 = some suffix7097 := by decide +kernel

private theorem ok_root_4_9_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix7097 = some suffix7117 := by decide +kernel

private theorem ok_root_4_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_9.l suffix6808 = some suffix7117 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.l T3_4.l T4_9.r T5_9.l suffix6809 = some suffix7117
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6881)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
            · exact ok_root_4_9_9_b2_b0
            · exact ok_root_4_9_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
            · exact ok_root_4_9_9_b2_b2
            · exact ok_root_4_9_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
            · exact ok_root_4_9_9_b2_b4
            · exact ok_root_4_9_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
            · exact ok_root_4_9_9_b2_b6
            · exact ok_root_4_9_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6838)
            · exact ok_root_4_9_9_b2_b8
            · exact ok_root_4_9_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
            · exact ok_root_4_9_9_b2_b10
            · exact ok_root_4_9_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
            · exact ok_root_4_9_9_b2_b12
            · exact ok_root_4_9_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6880)
            · exact ok_root_4_9_9_b2_b14
            · exact ok_root_4_9_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6882)
            · exact ok_root_4_9_9_b2_b16
            · exact ok_root_4_9_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6884)
            · exact ok_root_4_9_9_b2_b18
            · exact ok_root_4_9_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6916)
            · exact ok_root_4_9_9_b2_b20
            · exact ok_root_4_9_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6944)
            · exact ok_root_4_9_9_b2_b22
            · exact ok_root_4_9_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_4_9_9_b2_b24
            · exact ok_root_4_9_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
            · exact ok_root_4_9_9_b2_b26
            · exact ok_root_4_9_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
            · exact ok_root_4_9_9_b2_b28
            · exact ok_root_4_9_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7097)
            · exact ok_root_4_9_9_b2_b30
            · exact ok_root_4_9_9_b2_b31

private theorem ok_root_4_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_9.r suffix7117 = some suffix7118 := by decide +kernel

private theorem ok_root_4_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.r T4_9.l T5_9.l suffix7118 = some suffix7139 := by decide +kernel

private theorem ok_root_4_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.r T4_9.l T5_9.r suffix7139 = some suffix7139 := by decide +kernel

private theorem ok_root_4_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.r T4_9.r T5_9.l suffix7139 = some suffix7269 := by decide +kernel

private theorem ok_root_4_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.r T4_9.r T5_9.r suffix7269 = some suffix7270 := by decide +kernel

private theorem ok_root_4_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_9.l suffix7270 = some suffix7307 := by decide +kernel

private theorem ok_root_4_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_9.r suffix7307 = some suffix7308 := by decide +kernel

private theorem ok_root_4_9_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix7309 = some suffix7310 := by decide +kernel

private theorem ok_root_4_9_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix7310 = some suffix7311 := by decide +kernel

private theorem ok_root_4_9_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix7311 = some suffix7312 := by decide +kernel

private theorem ok_root_4_9_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix7312 = some suffix7313 := by decide +kernel

private theorem ok_root_4_9_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix7313 = some suffix7322 := by decide +kernel

private theorem ok_root_4_9_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix7322 = some suffix7323 := by decide +kernel

private theorem ok_root_4_9_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix7323 = some suffix7324 := by decide +kernel

private theorem ok_root_4_9_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix7324 = some suffix7325 := by decide +kernel

private theorem ok_root_4_9_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix7325 = some suffix7325 := by decide +kernel

private theorem ok_root_4_9_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix7325 = some suffix7325 := by decide +kernel

private theorem ok_root_4_9_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix7325 = some suffix7326 := by decide +kernel

private theorem ok_root_4_9_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix7326 = some suffix7326 := by decide +kernel

private theorem ok_root_4_9_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix7326 = some suffix7326 := by decide +kernel

private theorem ok_root_4_9_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix7326 = some suffix7326 := by decide +kernel

private theorem ok_root_4_9_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix7326 = some suffix7327 := by decide +kernel

private theorem ok_root_4_9_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix7327 = some suffix7328 := by decide +kernel

private theorem ok_root_4_9_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix7328 = some suffix7360 := by decide +kernel

private theorem ok_root_4_9_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix7360 = some suffix7375 := by decide +kernel

private theorem ok_root_4_9_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix7375 = some suffix7408 := by decide +kernel

private theorem ok_root_4_9_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix7408 = some suffix7429 := by decide +kernel

private theorem ok_root_4_9_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix7429 = some suffix7462 := by decide +kernel

private theorem ok_root_4_9_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix7462 = some suffix7483 := by decide +kernel

private theorem ok_root_4_9_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix7483 = some suffix7516 := by decide +kernel

private theorem ok_root_4_9_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix7516 = some suffix7541 := by decide +kernel

private theorem ok_root_4_9_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix7541 = some suffix7542 := by decide +kernel

private theorem ok_root_4_9_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix7542 = some suffix7544 := by decide +kernel

private theorem ok_root_4_9_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix7544 = some suffix7545 := by decide +kernel

private theorem ok_root_4_9_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix7545 = some suffix7552 := by decide +kernel

private theorem ok_root_4_9_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix7552 = some suffix7565 := by decide +kernel

private theorem ok_root_4_9_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix7565 = some suffix7566 := by decide +kernel

private theorem ok_root_4_9_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix7566 = some suffix7591 := by decide +kernel

private theorem ok_root_4_9_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix7591 = some suffix7610 := by decide +kernel

private theorem ok_root_4_9_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_9.l suffix7308 = some suffix7610 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.r T3_4.l T4_9.r T5_9.l suffix7309 = some suffix7610
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7328)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
            · exact ok_root_4_9_9_b10_b0
            · exact ok_root_4_9_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7312)
            · exact ok_root_4_9_9_b10_b2
            · exact ok_root_4_9_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7322)
            · exact ok_root_4_9_9_b10_b4
            · exact ok_root_4_9_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_4_9_9_b10_b6
            · exact ok_root_4_9_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
            · exact ok_root_4_9_9_b10_b8
            · exact ok_root_4_9_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
            · exact ok_root_4_9_9_b10_b10
            · exact ok_root_4_9_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
            · exact ok_root_4_9_9_b10_b12
            · exact ok_root_4_9_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7327)
            · exact ok_root_4_9_9_b10_b14
            · exact ok_root_4_9_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7360)
            · exact ok_root_4_9_9_b10_b16
            · exact ok_root_4_9_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7408)
            · exact ok_root_4_9_9_b10_b18
            · exact ok_root_4_9_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_4_9_9_b10_b20
            · exact ok_root_4_9_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7516)
            · exact ok_root_4_9_9_b10_b22
            · exact ok_root_4_9_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7542)
            · exact ok_root_4_9_9_b10_b24
            · exact ok_root_4_9_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_4_9_9_b10_b26
            · exact ok_root_4_9_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7565)
            · exact ok_root_4_9_9_b10_b28
            · exact ok_root_4_9_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
            · exact ok_root_4_9_9_b10_b30
            · exact ok_root_4_9_9_b10_b31

private theorem ok_root_4_9_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_9.r suffix7610 = some suffix7617 := by decide +kernel

private theorem ok_root_4_9_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_9.l suffix7617 = some suffix7626 := by decide +kernel

private theorem ok_root_4_9_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_9.r suffix7626 = some suffix7626 := by decide +kernel

private theorem ok_root_4_9_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.l suffix7626 = some suffix7755 := by decide +kernel

private theorem ok_root_4_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_9.r suffix7755 = some suffix7758 := by decide +kernel

private theorem ok_root_4_9_9_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l suffix7759 = some suffix7760 := by decide +kernel

private theorem ok_root_4_9_9_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r suffix7760 = some suffix7761 := by decide +kernel

private theorem ok_root_4_9_9_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l suffix7761 = some suffix7762 := by decide +kernel

private theorem ok_root_4_9_9_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r suffix7762 = some suffix7763 := by decide +kernel

private theorem ok_root_4_9_9_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l suffix7763 = some suffix7764 := by decide +kernel

private theorem ok_root_4_9_9_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r suffix7764 = some suffix7765 := by decide +kernel

private theorem ok_root_4_9_9_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l suffix7765 = some suffix7798 := by decide +kernel

private theorem ok_root_4_9_9_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r suffix7798 = some suffix7799 := by decide +kernel

private theorem ok_root_4_9_9_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l suffix7799 = some suffix7812 := by decide +kernel

private theorem ok_root_4_9_9_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r suffix7812 = some suffix7813 := by decide +kernel

private theorem ok_root_4_9_9_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l suffix7813 = some suffix7846 := by decide +kernel

private theorem ok_root_4_9_9_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r suffix7846 = some suffix7847 := by decide +kernel

private theorem ok_root_4_9_9_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l suffix7847 = some suffix7868 := by decide +kernel

private theorem ok_root_4_9_9_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r suffix7868 = some suffix7869 := by decide +kernel

private theorem ok_root_4_9_9_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l suffix7869 = some suffix7902 := by decide +kernel

private theorem ok_root_4_9_9_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r suffix7902 = some suffix7925 := by decide +kernel

private theorem ok_root_4_9_9_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.l suffix7925 = some suffix7926 := by decide +kernel

private theorem ok_root_4_9_9_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_9.l.r suffix7926 = some suffix7926 := by decide +kernel

private theorem ok_root_4_9_9_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.l suffix7926 = some suffix7927 := by decide +kernel

private theorem ok_root_4_9_9_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_9.l.r suffix7927 = some suffix7928 := by decide +kernel

private theorem ok_root_4_9_9_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.l suffix7928 = some suffix7929 := by decide +kernel

private theorem ok_root_4_9_9_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_9.l.r suffix7929 = some suffix7930 := by decide +kernel

private theorem ok_root_4_9_9_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.l suffix7930 = some suffix7957 := by decide +kernel

private theorem ok_root_4_9_9_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_9.l.r suffix7957 = some suffix7958 := by decide +kernel

private theorem ok_root_4_9_9_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.l suffix7958 = some suffix7959 := by decide +kernel

private theorem ok_root_4_9_9_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_9.l.r suffix7959 = some suffix7960 := by decide +kernel

private theorem ok_root_4_9_9_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.l suffix7960 = some suffix7992 := by decide +kernel

private theorem ok_root_4_9_9_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_9.l.r suffix7992 = some suffix7993 := by decide +kernel

private theorem ok_root_4_9_9_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.l suffix7993 = some suffix8017 := by decide +kernel

private theorem ok_root_4_9_9_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_9.l.r suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_4_9_9_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.l suffix8018 = some suffix8051 := by decide +kernel

private theorem ok_root_4_9_9_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_9.l.r suffix8051 = some suffix8080 := by decide +kernel

private theorem ok_root_4_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.l suffix7758 = some suffix8080 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.l suffix7759 = some suffix8080
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7799)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
            · exact ok_root_4_9_9_b16_b0
            · exact ok_root_4_9_9_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_4_9_9_b16_b2
            · exact ok_root_4_9_9_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7764)
            · exact ok_root_4_9_9_b16_b4
            · exact ok_root_4_9_9_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
            · exact ok_root_4_9_9_b16_b6
            · exact ok_root_4_9_9_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
            · exact ok_root_4_9_9_b16_b8
            · exact ok_root_4_9_9_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
            · exact ok_root_4_9_9_b16_b10
            · exact ok_root_4_9_9_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
            · exact ok_root_4_9_9_b16_b12
            · exact ok_root_4_9_9_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
            · exact ok_root_4_9_9_b16_b14
            · exact ok_root_4_9_9_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_4_9_9_b16_b16
            · exact ok_root_4_9_9_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
            · exact ok_root_4_9_9_b16_b18
            · exact ok_root_4_9_9_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_4_9_9_b16_b20
            · exact ok_root_4_9_9_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7957)
            · exact ok_root_4_9_9_b16_b22
            · exact ok_root_4_9_9_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7959)
            · exact ok_root_4_9_9_b16_b24
            · exact ok_root_4_9_9_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_4_9_9_b16_b26
            · exact ok_root_4_9_9_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_4_9_9_b16_b28
            · exact ok_root_4_9_9_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
            · exact ok_root_4_9_9_b16_b30
            · exact ok_root_4_9_9_b16_b31

private theorem ok_root_4_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_9.r suffix8080 = some suffix8085 := by decide +kernel

private theorem ok_root_4_9_9_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix8086 = some suffix8087 := by decide +kernel

private theorem ok_root_4_9_9_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix8087 = some suffix8088 := by decide +kernel

private theorem ok_root_4_9_9_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix8088 = some suffix8089 := by decide +kernel

private theorem ok_root_4_9_9_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix8089 = some suffix8090 := by decide +kernel

private theorem ok_root_4_9_9_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix8090 = some suffix8123 := by decide +kernel

private theorem ok_root_4_9_9_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix8123 = some suffix8124 := by decide +kernel

private theorem ok_root_4_9_9_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix8124 = some suffix8157 := by decide +kernel

private theorem ok_root_4_9_9_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix8157 = some suffix8158 := by decide +kernel

private theorem ok_root_4_9_9_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix8158 = some suffix8191 := by decide +kernel

private theorem ok_root_4_9_9_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix8191 = some suffix8221 := by decide +kernel

private theorem ok_root_4_9_9_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix8221 = some suffix8254 := by decide +kernel

private theorem ok_root_4_9_9_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix8254 = some suffix8282 := by decide +kernel

private theorem ok_root_4_9_9_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix8282 = some suffix8315 := by decide +kernel

private theorem ok_root_4_9_9_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix8315 = some suffix8348 := by decide +kernel

private theorem ok_root_4_9_9_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix8348 = some suffix8381 := by decide +kernel

private theorem ok_root_4_9_9_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix8381 = some suffix8414 := by decide +kernel

private theorem ok_root_4_9_9_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix8414 = some suffix8415 := by decide +kernel

private theorem ok_root_4_9_9_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix8415 = some suffix8416 := by decide +kernel

private theorem ok_root_4_9_9_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix8416 = some suffix8417 := by decide +kernel

private theorem ok_root_4_9_9_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix8417 = some suffix8418 := by decide +kernel

private theorem ok_root_4_9_9_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix8418 = some suffix8451 := by decide +kernel

private theorem ok_root_4_9_9_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix8451 = some suffix8452 := by decide +kernel

private theorem ok_root_4_9_9_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.l suffix8452 = some suffix8484 := by decide +kernel

private theorem ok_root_4_9_9_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.r T5_9.l.r suffix8484 = some suffix8485 := by decide +kernel

private theorem ok_root_4_9_9_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.l suffix8485 = some suffix8518 := by decide +kernel

private theorem ok_root_4_9_9_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.l T5_9.l.r suffix8518 = some suffix8519 := by decide +kernel

private theorem ok_root_4_9_9_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.l suffix8519 = some suffix8552 := by decide +kernel

private theorem ok_root_4_9_9_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.r.r T5_9.l.r suffix8552 = some suffix8553 := by decide +kernel

private theorem ok_root_4_9_9_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.l suffix8553 = some suffix8586 := by decide +kernel

private theorem ok_root_4_9_9_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.l T5_9.l.r suffix8586 = some suffix8619 := by decide +kernel

private theorem ok_root_4_9_9_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.l suffix8619 = some suffix8652 := by decide +kernel

private theorem ok_root_4_9_9_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.r.r T5_9.l.r suffix8652 = some suffix8685 := by decide +kernel

private theorem ok_root_4_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.l suffix8085 = some suffix8685 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.l suffix8086 = some suffix8685
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8087)
            · exact ok_root_4_9_9_b18_b0
            · exact ok_root_4_9_9_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8089)
            · exact ok_root_4_9_9_b18_b2
            · exact ok_root_4_9_9_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_4_9_9_b18_b4
            · exact ok_root_4_9_9_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_4_9_9_b18_b6
            · exact ok_root_4_9_9_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8191)
            · exact ok_root_4_9_9_b18_b8
            · exact ok_root_4_9_9_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
            · exact ok_root_4_9_9_b18_b10
            · exact ok_root_4_9_9_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8315)
            · exact ok_root_4_9_9_b18_b12
            · exact ok_root_4_9_9_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
            · exact ok_root_4_9_9_b18_b14
            · exact ok_root_4_9_9_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8415)
            · exact ok_root_4_9_9_b18_b16
            · exact ok_root_4_9_9_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8417)
            · exact ok_root_4_9_9_b18_b18
            · exact ok_root_4_9_9_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8451)
            · exact ok_root_4_9_9_b18_b20
            · exact ok_root_4_9_9_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8484)
            · exact ok_root_4_9_9_b18_b22
            · exact ok_root_4_9_9_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
            · exact ok_root_4_9_9_b18_b24
            · exact ok_root_4_9_9_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8552)
            · exact ok_root_4_9_9_b18_b26
            · exact ok_root_4_9_9_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
            · exact ok_root_4_9_9_b18_b28
            · exact ok_root_4_9_9_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_4_9_9_b18_b30
            · exact ok_root_4_9_9_b18_b31

private theorem ok_root_4_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_9.r suffix8685 = some suffix8694 := by decide +kernel

private theorem ok_root_4_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.l suffix8694 = some suffix8852 := by decide +kernel

private theorem ok_root_4_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.l T5_9.r suffix8852 = some suffix8853 := by decide +kernel

private theorem ok_root_4_9_9_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l suffix8854 = some suffix8885 := by decide +kernel

private theorem ok_root_4_9_9_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r suffix8885 = some suffix8886 := by decide +kernel

private theorem ok_root_4_9_9_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l suffix8886 = some suffix8916 := by decide +kernel

private theorem ok_root_4_9_9_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r suffix8916 = some suffix8917 := by decide +kernel

private theorem ok_root_4_9_9_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l suffix8917 = some suffix8918 := by decide +kernel

private theorem ok_root_4_9_9_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r suffix8918 = some suffix8918 := by decide +kernel

private theorem ok_root_4_9_9_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l suffix8918 = some suffix8919 := by decide +kernel

private theorem ok_root_4_9_9_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r suffix8919 = some suffix8919 := by decide +kernel

private theorem ok_root_4_9_9_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l suffix8919 = some suffix8952 := by decide +kernel

private theorem ok_root_4_9_9_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r suffix8952 = some suffix8980 := by decide +kernel

private theorem ok_root_4_9_9_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l suffix8980 = some suffix9013 := by decide +kernel

private theorem ok_root_4_9_9_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r suffix9013 = some suffix9044 := by decide +kernel

private theorem ok_root_4_9_9_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l suffix9044 = some suffix9045 := by decide +kernel

private theorem ok_root_4_9_9_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r suffix9045 = some suffix9046 := by decide +kernel

private theorem ok_root_4_9_9_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l suffix9046 = some suffix9047 := by decide +kernel

private theorem ok_root_4_9_9_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r suffix9047 = some suffix9048 := by decide +kernel

private theorem ok_root_4_9_9_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.l suffix9048 = some suffix9081 := by decide +kernel

private theorem ok_root_4_9_9_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.l T5_9.l.r suffix9081 = some suffix9082 := by decide +kernel

private theorem ok_root_4_9_9_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.l suffix9082 = some suffix9113 := by decide +kernel

private theorem ok_root_4_9_9_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.l T4_9.r.r T5_9.l.r suffix9113 = some suffix9114 := by decide +kernel

private theorem ok_root_4_9_9_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.l suffix9114 = some suffix9115 := by decide +kernel

private theorem ok_root_4_9_9_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.l T5_9.l.r suffix9115 = some suffix9116 := by decide +kernel

private theorem ok_root_4_9_9_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.l suffix9116 = some suffix9117 := by decide +kernel

private theorem ok_root_4_9_9_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_9.l.r suffix9117 = some suffix9118 := by decide +kernel

private theorem ok_root_4_9_9_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.l suffix9118 = some suffix9151 := by decide +kernel

private theorem ok_root_4_9_9_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_9.l.r suffix9151 = some suffix9184 := by decide +kernel

private theorem ok_root_4_9_9_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.l suffix9184 = some suffix9217 := by decide +kernel

private theorem ok_root_4_9_9_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_9.l.r suffix9217 = some suffix9250 := by decide +kernel

private theorem ok_root_4_9_9_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.l suffix9250 = some suffix9251 := by decide +kernel

private theorem ok_root_4_9_9_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_9.l.r suffix9251 = some suffix9252 := by decide +kernel

private theorem ok_root_4_9_9_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.l suffix9252 = some suffix9253 := by decide +kernel

private theorem ok_root_4_9_9_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_9.l.r suffix9253 = some suffix9254 := by decide +kernel

private theorem ok_root_4_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.l suffix8853 = some suffix9254 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.l suffix8854 = some suffix9254
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
            · exact ok_root_4_9_9_b22_b0
            · exact ok_root_4_9_9_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
            · exact ok_root_4_9_9_b22_b2
            · exact ok_root_4_9_9_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8918)
            · exact ok_root_4_9_9_b22_b4
            · exact ok_root_4_9_9_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8919)
            · exact ok_root_4_9_9_b22_b6
            · exact ok_root_4_9_9_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_4_9_9_b22_b8
            · exact ok_root_4_9_9_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9013)
            · exact ok_root_4_9_9_b22_b10
            · exact ok_root_4_9_9_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
            · exact ok_root_4_9_9_b22_b12
            · exact ok_root_4_9_9_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
            · exact ok_root_4_9_9_b22_b14
            · exact ok_root_4_9_9_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9118)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9081)
            · exact ok_root_4_9_9_b22_b16
            · exact ok_root_4_9_9_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9113)
            · exact ok_root_4_9_9_b22_b18
            · exact ok_root_4_9_9_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
            · exact ok_root_4_9_9_b22_b20
            · exact ok_root_4_9_9_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_4_9_9_b22_b22
            · exact ok_root_4_9_9_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_4_9_9_b22_b24
            · exact ok_root_4_9_9_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
            · exact ok_root_4_9_9_b22_b26
            · exact ok_root_4_9_9_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
            · exact ok_root_4_9_9_b22_b28
            · exact ok_root_4_9_9_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
            · exact ok_root_4_9_9_b22_b30
            · exact ok_root_4_9_9_b22_b31

private theorem ok_root_4_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_9.r suffix9254 = some suffix9261 := by decide +kernel

private theorem ok_root_4_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.l suffix9261 = some suffix9500 := by decide +kernel

private theorem ok_root_4_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_9.r suffix9500 = some suffix9506 := by decide +kernel

private theorem ok_root_4_9_9_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix9507 = some suffix9540 := by decide +kernel

private theorem ok_root_4_9_9_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix9540 = some suffix9570 := by decide +kernel

private theorem ok_root_4_9_9_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix9570 = some suffix9603 := by decide +kernel

private theorem ok_root_4_9_9_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix9603 = some suffix9636 := by decide +kernel

private theorem ok_root_4_9_9_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix9636 = some suffix9669 := by decide +kernel

private theorem ok_root_4_9_9_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix9669 = some suffix9702 := by decide +kernel

private theorem ok_root_4_9_9_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix9702 = some suffix9735 := by decide +kernel

private theorem ok_root_4_9_9_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix9735 = some suffix9768 := by decide +kernel

private theorem ok_root_4_9_9_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix9768 = some suffix9785 := by decide +kernel

private theorem ok_root_4_9_9_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix9785 = some suffix9793 := by decide +kernel

private theorem ok_root_4_9_9_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix9793 = some suffix9819 := by decide +kernel

private theorem ok_root_4_9_9_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix9819 = some suffix9846 := by decide +kernel

private theorem ok_root_4_9_9_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix9846 = some suffix9875 := by decide +kernel

private theorem ok_root_4_9_9_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix9875 = some suffix9901 := by decide +kernel

private theorem ok_root_4_9_9_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix9901 = some suffix9934 := by decide +kernel

private theorem ok_root_4_9_9_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix9934 = some suffix9967 := by decide +kernel

private theorem ok_root_4_9_9_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.l suffix9967 = some suffix10000 := by decide +kernel

private theorem ok_root_4_9_9_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_9.l.r suffix10000 = some suffix10033 := by decide +kernel

private theorem ok_root_4_9_9_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.l suffix10033 = some suffix10066 := by decide +kernel

private theorem ok_root_4_9_9_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_9.l.r suffix10066 = some suffix10099 := by decide +kernel

private theorem ok_root_4_9_9_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.l suffix10099 = some suffix10132 := by decide +kernel

private theorem ok_root_4_9_9_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_9.l.r suffix10132 = some suffix10165 := by decide +kernel

private theorem ok_root_4_9_9_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.l suffix10165 = some suffix10198 := by decide +kernel

private theorem ok_root_4_9_9_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_9.l.r suffix10198 = some suffix10231 := by decide +kernel

private theorem ok_root_4_9_9_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.l suffix10231 = some suffix10252 := by decide +kernel

private theorem ok_root_4_9_9_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_9.l.r suffix10252 = some suffix10271 := by decide +kernel

private theorem ok_root_4_9_9_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.l suffix10271 = some suffix10272 := by decide +kernel

private theorem ok_root_4_9_9_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_9.l.r suffix10272 = some suffix10300 := by decide +kernel

private theorem ok_root_4_9_9_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.l suffix10300 = some suffix10333 := by decide +kernel

private theorem ok_root_4_9_9_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_9.l.r suffix10333 = some suffix10366 := by decide +kernel

private theorem ok_root_4_9_9_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.l suffix10366 = some suffix10399 := by decide +kernel

private theorem ok_root_4_9_9_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_9.l.r suffix10399 = some suffix10432 := by decide +kernel

private theorem ok_root_4_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.l suffix9506 = some suffix10432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.l suffix9507 = some suffix10432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9768)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9540)
            · exact ok_root_4_9_9_b26_b0
            · exact ok_root_4_9_9_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_4_9_9_b26_b2
            · exact ok_root_4_9_9_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9669)
            · exact ok_root_4_9_9_b26_b4
            · exact ok_root_4_9_9_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9735)
            · exact ok_root_4_9_9_b26_b6
            · exact ok_root_4_9_9_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9785)
            · exact ok_root_4_9_9_b26_b8
            · exact ok_root_4_9_9_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9819)
            · exact ok_root_4_9_9_b26_b10
            · exact ok_root_4_9_9_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9875)
            · exact ok_root_4_9_9_b26_b12
            · exact ok_root_4_9_9_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9934)
            · exact ok_root_4_9_9_b26_b14
            · exact ok_root_4_9_9_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_4_9_9_b26_b16
            · exact ok_root_4_9_9_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
            · exact ok_root_4_9_9_b26_b18
            · exact ok_root_4_9_9_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10132)
            · exact ok_root_4_9_9_b26_b20
            · exact ok_root_4_9_9_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10198)
            · exact ok_root_4_9_9_b26_b22
            · exact ok_root_4_9_9_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_4_9_9_b26_b24
            · exact ok_root_4_9_9_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
            · exact ok_root_4_9_9_b26_b26
            · exact ok_root_4_9_9_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10333)
            · exact ok_root_4_9_9_b26_b28
            · exact ok_root_4_9_9_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
            · exact ok_root_4_9_9_b26_b30
            · exact ok_root_4_9_9_b26_b31

private theorem ok_root_4_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_9.r suffix10432 = some suffix10665 := by decide +kernel

private theorem ok_root_4_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.l suffix10665 = some suffix10798 := by decide +kernel

private theorem ok_root_4_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_9.r suffix10798 = some suffix10801 := by decide +kernel

private theorem ok_root_4_9_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix10802 = some suffix10835 := by decide +kernel

private theorem ok_root_4_9_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix10835 = some suffix10865 := by decide +kernel

private theorem ok_root_4_9_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix10865 = some suffix10898 := by decide +kernel

private theorem ok_root_4_9_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix10898 = some suffix10931 := by decide +kernel

private theorem ok_root_4_9_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix10931 = some suffix10932 := by decide +kernel

private theorem ok_root_4_9_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix10932 = some suffix10933 := by decide +kernel

private theorem ok_root_4_9_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix10933 = some suffix10934 := by decide +kernel

private theorem ok_root_4_9_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix10934 = some suffix10935 := by decide +kernel

private theorem ok_root_4_9_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix10935 = some suffix10961 := by decide +kernel

private theorem ok_root_4_9_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix10961 = some suffix10978 := by decide +kernel

private theorem ok_root_4_9_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix10978 = some suffix11011 := by decide +kernel

private theorem ok_root_4_9_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix11011 = some suffix11041 := by decide +kernel

private theorem ok_root_4_9_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix11041 = some suffix11042 := by decide +kernel

private theorem ok_root_4_9_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix11042 = some suffix11043 := by decide +kernel

private theorem ok_root_4_9_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix11043 = some suffix11044 := by decide +kernel

private theorem ok_root_4_9_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix11044 = some suffix11045 := by decide +kernel

private theorem ok_root_4_9_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.l suffix11045 = some suffix11078 := by decide +kernel

private theorem ok_root_4_9_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.l T5_9.l.r suffix11078 = some suffix11111 := by decide +kernel

private theorem ok_root_4_9_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.l suffix11111 = some suffix11144 := by decide +kernel

private theorem ok_root_4_9_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_9.r.r T5_9.l.r suffix11144 = some suffix11177 := by decide +kernel

private theorem ok_root_4_9_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.l suffix11177 = some suffix11178 := by decide +kernel

private theorem ok_root_4_9_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.l T5_9.l.r suffix11178 = some suffix11179 := by decide +kernel

private theorem ok_root_4_9_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.l suffix11179 = some suffix11180 := by decide +kernel

private theorem ok_root_4_9_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_9.r.r T5_9.l.r suffix11180 = some suffix11181 := by decide +kernel

private theorem ok_root_4_9_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.l suffix11181 = some suffix11214 := by decide +kernel

private theorem ok_root_4_9_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.l T5_9.l.r suffix11214 = some suffix11246 := by decide +kernel

private theorem ok_root_4_9_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.l suffix11246 = some suffix11279 := by decide +kernel

private theorem ok_root_4_9_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_9.r.r T5_9.l.r suffix11279 = some suffix11312 := by decide +kernel

private theorem ok_root_4_9_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.l suffix11312 = some suffix11313 := by decide +kernel

private theorem ok_root_4_9_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.l T5_9.l.r suffix11313 = some suffix11314 := by decide +kernel

private theorem ok_root_4_9_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.l suffix11314 = some suffix11315 := by decide +kernel

private theorem ok_root_4_9_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_9.r.r T5_9.l.r suffix11315 = some suffix11316 := by decide +kernel

private theorem ok_root_4_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.l suffix10801 = some suffix11316 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.l suffix10802 = some suffix11316
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11045)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10935)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
            · exact ok_root_4_9_9_b30_b0
            · exact ok_root_4_9_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
            · exact ok_root_4_9_9_b30_b2
            · exact ok_root_4_9_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10932)
            · exact ok_root_4_9_9_b30_b4
            · exact ok_root_4_9_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
            · exact ok_root_4_9_9_b30_b6
            · exact ok_root_4_9_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
            · exact ok_root_4_9_9_b30_b8
            · exact ok_root_4_9_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11011)
            · exact ok_root_4_9_9_b30_b10
            · exact ok_root_4_9_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11042)
            · exact ok_root_4_9_9_b30_b12
            · exact ok_root_4_9_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11044)
            · exact ok_root_4_9_9_b30_b14
            · exact ok_root_4_9_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11078)
            · exact ok_root_4_9_9_b30_b16
            · exact ok_root_4_9_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
            · exact ok_root_4_9_9_b30_b18
            · exact ok_root_4_9_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11178)
            · exact ok_root_4_9_9_b30_b20
            · exact ok_root_4_9_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11180)
            · exact ok_root_4_9_9_b30_b22
            · exact ok_root_4_9_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_4_9_9_b30_b24
            · exact ok_root_4_9_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11279)
            · exact ok_root_4_9_9_b30_b26
            · exact ok_root_4_9_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
            · exact ok_root_4_9_9_b30_b28
            · exact ok_root_4_9_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11315)
            · exact ok_root_4_9_9_b30_b30
            · exact ok_root_4_9_9_b30_b31

private theorem ok_root_4_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_9.r suffix11316 = some suffix11453 := by decide +kernel

private theorem ok_root_4_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_9.v) T1_6 T2_7 T3_4 T4_9 T5_9 suffix6690 = some suffix11453 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_9 T5_9 suffix6691 = some suffix11453
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_4_9_9_b0
            · exact ok_root_4_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7117)
            · exact ok_root_4_9_9_b2
            · exact ok_root_4_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
            · exact ok_root_4_9_9_b4
            · exact ok_root_4_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_4_9_9_b6
            · exact ok_root_4_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7307)
            · exact ok_root_4_9_9_b8
            · exact ok_root_4_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7610)
            · exact ok_root_4_9_9_b10
            · exact ok_root_4_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
            · exact ok_root_4_9_9_b12
            · exact ok_root_4_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7755)
            · exact ok_root_4_9_9_b14
            · exact ok_root_4_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
            · exact ok_root_4_9_9_b16
            · exact ok_root_4_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8685)
            · exact ok_root_4_9_9_b18
            · exact ok_root_4_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
            · exact ok_root_4_9_9_b20
            · exact ok_root_4_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9254)
            · exact ok_root_4_9_9_b22
            · exact ok_root_4_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
            · exact ok_root_4_9_9_b24
            · exact ok_root_4_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10432)
            · exact ok_root_4_9_9_b26
            · exact ok_root_4_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
            · exact ok_root_4_9_9_b28
            · exact ok_root_4_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
            · exact ok_root_4_9_9_b30
            · exact ok_root_4_9_9_b31

private theorem ok_root_4_9_10 : run_root_4_9 T5_10 suffix11453 = some suffix11456 := by decide +kernel

private theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix802 = some suffix11456 := by
  have h12 : allH [] run_root_4_9 suffix11456 = some suffix11456 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

private noncomputable def run_root_4_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_10.v).add v.v) T1_6 T2_7 T3_4 T4_10 v

private theorem ok_root_4_10_0 : run_root_4_10 T5_0 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_1 : run_root_4_10 T5_1 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_2 : run_root_4_10 T5_2 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_3 : run_root_4_10 T5_3 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_4 : run_root_4_10 T5_4 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_5 : run_root_4_10 T5_5 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_6 : run_root_4_10 T5_6 suffix11456 = some suffix11456 := by decide +kernel

private theorem ok_root_4_10_7 : run_root_4_10 T5_7 suffix11456 = some suffix11457 := by decide +kernel

private theorem ok_root_4_10_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.l suffix11458 = some suffix11465 := by decide +kernel

private theorem ok_root_4_10_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_8.r suffix11465 = some suffix11592 := by decide +kernel

private theorem ok_root_4_10_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.l suffix11592 = some suffix11592 := by decide +kernel

private theorem ok_root_4_10_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_8.r suffix11592 = some suffix11593 := by decide +kernel

private theorem ok_root_4_10_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.l suffix11593 = some suffix11597 := by decide +kernel

private theorem ok_root_4_10_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_8.r suffix11597 = some suffix11668 := by decide +kernel

private theorem ok_root_4_10_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.l suffix11668 = some suffix11668 := by decide +kernel

private theorem ok_root_4_10_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_8.r suffix11668 = some suffix11669 := by decide +kernel

private theorem ok_root_4_10_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_10.l T5_8.l suffix11669 = some suffix11670 := by decide +kernel

private theorem ok_root_4_10_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_10.l T5_8.r suffix11670 = some suffix11717 := by decide +kernel

private theorem ok_root_4_10_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_10.r T5_8.l suffix11717 = some suffix11717 := by decide +kernel

private theorem ok_root_4_10_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_10.r T5_8.r suffix11717 = some suffix11718 := by decide +kernel

private theorem ok_root_4_10_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_10.l T5_8.l suffix11718 = some suffix11719 := by decide +kernel

private theorem ok_root_4_10_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_10.l T5_8.r suffix11719 = some suffix11756 := by decide +kernel

private theorem ok_root_4_10_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_10.r T5_8.l suffix11756 = some suffix11756 := by decide +kernel

private theorem ok_root_4_10_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_10.r T5_8.r suffix11756 = some suffix11757 := by decide +kernel

private theorem ok_root_4_10_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_10.l T5_8.l suffix11757 = some suffix11760 := by decide +kernel

private theorem ok_root_4_10_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_10.l T5_8.r suffix11760 = some suffix11965 := by decide +kernel

private theorem ok_root_4_10_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_10.r T5_8.l suffix11965 = some suffix11965 := by decide +kernel

private theorem ok_root_4_10_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_10.r T5_8.r suffix11965 = some suffix11966 := by decide +kernel

private theorem ok_root_4_10_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_10.l T5_8.l suffix11966 = some suffix11967 := by decide +kernel

private theorem ok_root_4_10_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_10.l T5_8.r suffix11967 = some suffix12108 := by decide +kernel

private theorem ok_root_4_10_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.r T4_10.r T5_8.l suffix12108 = some suffix12108 := by decide +kernel

private theorem ok_root_4_10_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_10.r T5_8.r suffix12108 = some suffix12109 := by decide +kernel

private theorem ok_root_4_10_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_10.l T5_8.l suffix12109 = some suffix12109 := by decide +kernel

private theorem ok_root_4_10_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_10.l T5_8.r suffix12109 = some suffix12209 := by decide +kernel

private theorem ok_root_4_10_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_10.r T5_8.l suffix12209 = some suffix12209 := by decide +kernel

private theorem ok_root_4_10_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_10.r T5_8.r suffix12209 = some suffix12210 := by decide +kernel

private theorem ok_root_4_10_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_10.l T5_8.l suffix12210 = some suffix12211 := by decide +kernel

private theorem ok_root_4_10_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_10.l T5_8.r suffix12211 = some suffix12296 := by decide +kernel

private theorem ok_root_4_10_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_10.r T5_8.l suffix12296 = some suffix12296 := by decide +kernel

private theorem ok_root_4_10_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_10.r T5_8.r suffix12296 = some suffix12297 := by decide +kernel

private theorem ok_root_4_10_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_10.v).add T5_8.v) T1_6 T2_7 T3_4 T4_10 T5_8 suffix11457 = some suffix12297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_10 T5_8 suffix11458 = some suffix12297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11465)
            · exact ok_root_4_10_8_b0
            · exact ok_root_4_10_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
            · exact ok_root_4_10_8_b2
            · exact ok_root_4_10_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11597)
            · exact ok_root_4_10_8_b4
            · exact ok_root_4_10_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
            · exact ok_root_4_10_8_b6
            · exact ok_root_4_10_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11670)
            · exact ok_root_4_10_8_b8
            · exact ok_root_4_10_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11717)
            · exact ok_root_4_10_8_b10
            · exact ok_root_4_10_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
            · exact ok_root_4_10_8_b12
            · exact ok_root_4_10_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11756)
            · exact ok_root_4_10_8_b14
            · exact ok_root_4_10_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11760)
            · exact ok_root_4_10_8_b16
            · exact ok_root_4_10_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11965)
            · exact ok_root_4_10_8_b18
            · exact ok_root_4_10_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_4_10_8_b20
            · exact ok_root_4_10_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12108)
            · exact ok_root_4_10_8_b22
            · exact ok_root_4_10_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
            · exact ok_root_4_10_8_b24
            · exact ok_root_4_10_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12209)
            · exact ok_root_4_10_8_b26
            · exact ok_root_4_10_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12211)
            · exact ok_root_4_10_8_b28
            · exact ok_root_4_10_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
            · exact ok_root_4_10_8_b30
            · exact ok_root_4_10_8_b31

private theorem ok_root_4_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_9.l suffix12298 = some suffix12341 := by decide +kernel

private theorem ok_root_4_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_10.l T5_9.r suffix12341 = some suffix12342 := by decide +kernel

private theorem ok_root_4_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_9.l suffix12342 = some suffix12343 := by decide +kernel

private theorem ok_root_4_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_10.r T5_9.r suffix12343 = some suffix12343 := by decide +kernel

private theorem ok_root_4_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_9.l suffix12343 = some suffix12377 := by decide +kernel

private theorem ok_root_4_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.r T4_10.l T5_9.r suffix12377 = some suffix12377 := by decide +kernel

private theorem ok_root_4_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_9.l suffix12377 = some suffix12378 := by decide +kernel

private theorem ok_root_4_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.r T4_10.r T5_9.r suffix12378 = some suffix12378 := by decide +kernel

private theorem ok_root_4_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.l T4_10.l T5_9.l suffix12378 = some suffix12505 := by decide +kernel

private theorem ok_root_4_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.l T4_10.l T5_9.r suffix12505 = some suffix12511 := by decide +kernel

private theorem ok_root_4_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.l T4_10.r T5_9.l suffix12511 = some suffix12512 := by decide +kernel

private theorem ok_root_4_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.l T4_10.r T5_9.r suffix12512 = some suffix12513 := by decide +kernel

private theorem ok_root_4_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_10.l T5_9.l suffix12513 = some suffix12605 := by decide +kernel

private theorem ok_root_4_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_10.l T5_9.r suffix12605 = some suffix12609 := by decide +kernel

private theorem ok_root_4_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_4.r T4_10.r T5_9.l suffix12609 = some suffix12610 := by decide +kernel

private theorem ok_root_4_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_4.r T4_10.r T5_9.r suffix12610 = some suffix12611 := by decide +kernel

private theorem ok_root_4_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_10.l T5_9.l suffix12611 = some suffix12824 := by decide +kernel

private theorem ok_root_4_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_10.l T5_9.r suffix12824 = some suffix12827 := by decide +kernel

private theorem ok_root_4_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.l T4_10.r T5_9.l suffix12827 = some suffix12828 := by decide +kernel

private theorem ok_root_4_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.l T4_10.r T5_9.r suffix12828 = some suffix12828 := by decide +kernel

private theorem ok_root_4_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_10.l T5_9.l suffix12828 = some suffix12985 := by decide +kernel

private theorem ok_root_4_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_10.l T5_9.r suffix12985 = some suffix12989 := by decide +kernel

private theorem ok_root_4_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_4.r T4_10.r T5_9.l suffix12989 = some suffix12990 := by decide +kernel

private theorem ok_root_4_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_4.r T4_10.r T5_9.r suffix12990 = some suffix12990 := by decide +kernel

private theorem ok_root_4_10_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_10.l.l T5_9.l.l suffix12991 = some suffix13024 := by decide +kernel

private theorem ok_root_4_10_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_10.l.l T5_9.l.r suffix13024 = some suffix13050 := by decide +kernel

private theorem ok_root_4_10_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_10.l.r T5_9.l.l suffix13050 = some suffix13051 := by decide +kernel

private theorem ok_root_4_10_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_10.l.r T5_9.l.r suffix13051 = some suffix13052 := by decide +kernel

private theorem ok_root_4_10_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_10.l.l T5_9.l.l suffix13052 = some suffix13085 := by decide +kernel

private theorem ok_root_4_10_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_10.l.l T5_9.l.r suffix13085 = some suffix13118 := by decide +kernel

private theorem ok_root_4_10_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_10.l.r T5_9.l.l suffix13118 = some suffix13119 := by decide +kernel

private theorem ok_root_4_10_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_10.l.r T5_9.l.r suffix13119 = some suffix13135 := by decide +kernel

private theorem ok_root_4_10_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_10.l.l T5_9.l.l suffix13135 = some suffix13136 := by decide +kernel

private theorem ok_root_4_10_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_10.l.l T5_9.l.r suffix13136 = some suffix13157 := by decide +kernel

private theorem ok_root_4_10_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_10.l.r T5_9.l.l suffix13157 = some suffix13158 := by decide +kernel

private theorem ok_root_4_10_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_10.l.r T5_9.l.r suffix13158 = some suffix13159 := by decide +kernel

private theorem ok_root_4_10_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_10.l.l T5_9.l.l suffix13159 = some suffix13192 := by decide +kernel

private theorem ok_root_4_10_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_10.l.l T5_9.l.r suffix13192 = some suffix13225 := by decide +kernel

private theorem ok_root_4_10_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_10.l.r T5_9.l.l suffix13225 = some suffix13226 := by decide +kernel

private theorem ok_root_4_10_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_10.l.r T5_9.l.r suffix13226 = some suffix13227 := by decide +kernel

private theorem ok_root_4_10_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_10.l.l T5_9.l.l suffix13227 = some suffix13253 := by decide +kernel

private theorem ok_root_4_10_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_10.l.l T5_9.l.r suffix13253 = some suffix13277 := by decide +kernel

private theorem ok_root_4_10_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_10.l.r T5_9.l.l suffix13277 = some suffix13278 := by decide +kernel

private theorem ok_root_4_10_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_10.l.r T5_9.l.r suffix13278 = some suffix13279 := by decide +kernel

private theorem ok_root_4_10_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_10.l.l T5_9.l.l suffix13279 = some suffix13312 := by decide +kernel

private theorem ok_root_4_10_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_10.l.l T5_9.l.r suffix13312 = some suffix13345 := by decide +kernel

private theorem ok_root_4_10_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_10.l.r T5_9.l.l suffix13345 = some suffix13366 := by decide +kernel

private theorem ok_root_4_10_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_10.l.r T5_9.l.r suffix13366 = some suffix13381 := by decide +kernel

private theorem ok_root_4_10_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_10.l.l T5_9.l.l suffix13381 = some suffix13382 := by decide +kernel

private theorem ok_root_4_10_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_10.l.l T5_9.l.r suffix13382 = some suffix13403 := by decide +kernel

private theorem ok_root_4_10_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_10.l.r T5_9.l.l suffix13403 = some suffix13404 := by decide +kernel

private theorem ok_root_4_10_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_10.l.r T5_9.l.r suffix13404 = some suffix13405 := by decide +kernel

private theorem ok_root_4_10_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_10.l.l T5_9.l.l suffix13405 = some suffix13436 := by decide +kernel

private theorem ok_root_4_10_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_10.l.l T5_9.l.r suffix13436 = some suffix13469 := by decide +kernel

private theorem ok_root_4_10_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_10.l.r T5_9.l.l suffix13469 = some suffix13470 := by decide +kernel

private theorem ok_root_4_10_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_10.l.r T5_9.l.r suffix13470 = some suffix13495 := by decide +kernel

private theorem ok_root_4_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_10.l T5_9.l suffix12990 = some suffix13495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.l T4_10.l T5_9.l suffix12991 = some suffix13495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13024)
            · exact ok_root_4_10_9_b24_b0
            · exact ok_root_4_10_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13051)
            · exact ok_root_4_10_9_b24_b2
            · exact ok_root_4_10_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13085)
            · exact ok_root_4_10_9_b24_b4
            · exact ok_root_4_10_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13119)
            · exact ok_root_4_10_9_b24_b6
            · exact ok_root_4_10_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13136)
            · exact ok_root_4_10_9_b24_b8
            · exact ok_root_4_10_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13158)
            · exact ok_root_4_10_9_b24_b10
            · exact ok_root_4_10_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13192)
            · exact ok_root_4_10_9_b24_b12
            · exact ok_root_4_10_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13226)
            · exact ok_root_4_10_9_b24_b14
            · exact ok_root_4_10_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_4_10_9_b24_b16
            · exact ok_root_4_10_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13278)
            · exact ok_root_4_10_9_b24_b18
            · exact ok_root_4_10_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13312)
            · exact ok_root_4_10_9_b24_b20
            · exact ok_root_4_10_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13366)
            · exact ok_root_4_10_9_b24_b22
            · exact ok_root_4_10_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13382)
            · exact ok_root_4_10_9_b24_b24
            · exact ok_root_4_10_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13404)
            · exact ok_root_4_10_9_b24_b26
            · exact ok_root_4_10_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
            · exact ok_root_4_10_9_b24_b28
            · exact ok_root_4_10_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13470)
            · exact ok_root_4_10_9_b24_b30
            · exact ok_root_4_10_9_b24_b31

private theorem ok_root_4_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_10.l T5_9.r suffix13495 = some suffix13604 := by decide +kernel

private theorem ok_root_4_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.l T4_10.r T5_9.l suffix13604 = some suffix13609 := by decide +kernel

private theorem ok_root_4_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.l T4_10.r T5_9.r suffix13609 = some suffix13611 := by decide +kernel

private theorem ok_root_4_10_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix13612 = some suffix13645 := by decide +kernel

private theorem ok_root_4_10_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix13645 = some suffix13678 := by decide +kernel

private theorem ok_root_4_10_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix13678 = some suffix13679 := by decide +kernel

private theorem ok_root_4_10_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix13679 = some suffix13701 := by decide +kernel

private theorem ok_root_4_10_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix13701 = some suffix13702 := by decide +kernel

private theorem ok_root_4_10_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix13702 = some suffix13703 := by decide +kernel

private theorem ok_root_4_10_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix13703 = some suffix13704 := by decide +kernel

private theorem ok_root_4_10_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix13704 = some suffix13705 := by decide +kernel

private theorem ok_root_4_10_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix13705 = some suffix13737 := by decide +kernel

private theorem ok_root_4_10_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix13737 = some suffix13770 := by decide +kernel

private theorem ok_root_4_10_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix13770 = some suffix13793 := by decide +kernel

private theorem ok_root_4_10_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix13793 = some suffix13794 := by decide +kernel

private theorem ok_root_4_10_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix13794 = some suffix13795 := by decide +kernel

private theorem ok_root_4_10_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix13795 = some suffix13796 := by decide +kernel

private theorem ok_root_4_10_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix13796 = some suffix13797 := by decide +kernel

private theorem ok_root_4_10_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix13797 = some suffix13798 := by decide +kernel

private theorem ok_root_4_10_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix13798 = some suffix13831 := by decide +kernel

private theorem ok_root_4_10_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix13831 = some suffix13864 := by decide +kernel

private theorem ok_root_4_10_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix13864 = some suffix13894 := by decide +kernel

private theorem ok_root_4_10_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix13894 = some suffix13921 := by decide +kernel

private theorem ok_root_4_10_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix13921 = some suffix13922 := by decide +kernel

private theorem ok_root_4_10_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix13922 = some suffix13923 := by decide +kernel

private theorem ok_root_4_10_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix13923 = some suffix13924 := by decide +kernel

private theorem ok_root_4_10_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix13924 = some suffix13925 := by decide +kernel

private theorem ok_root_4_10_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix13925 = some suffix13958 := by decide +kernel

private theorem ok_root_4_10_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix13958 = some suffix13991 := by decide +kernel

private theorem ok_root_4_10_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix13991 = some suffix13992 := by decide +kernel

private theorem ok_root_4_10_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix13992 = some suffix13993 := by decide +kernel

private theorem ok_root_4_10_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix13993 = some suffix13994 := by decide +kernel

private theorem ok_root_4_10_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix13994 = some suffix13995 := by decide +kernel

private theorem ok_root_4_10_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix13995 = some suffix13996 := by decide +kernel

private theorem ok_root_4_10_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_6.r.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix13996 = some suffix13997 := by decide +kernel

private theorem ok_root_4_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_10.l T5_9.l suffix13611 = some suffix13997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.r T4_10.l T5_9.l suffix13612 = some suffix13997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13798)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13645)
            · exact ok_root_4_10_9_b28_b0
            · exact ok_root_4_10_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13679)
            · exact ok_root_4_10_9_b28_b2
            · exact ok_root_4_10_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13702)
            · exact ok_root_4_10_9_b28_b4
            · exact ok_root_4_10_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13704)
            · exact ok_root_4_10_9_b28_b6
            · exact ok_root_4_10_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13737)
            · exact ok_root_4_10_9_b28_b8
            · exact ok_root_4_10_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13793)
            · exact ok_root_4_10_9_b28_b10
            · exact ok_root_4_10_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13795)
            · exact ok_root_4_10_9_b28_b12
            · exact ok_root_4_10_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13797)
            · exact ok_root_4_10_9_b28_b14
            · exact ok_root_4_10_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13831)
            · exact ok_root_4_10_9_b28_b16
            · exact ok_root_4_10_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
            · exact ok_root_4_10_9_b28_b18
            · exact ok_root_4_10_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13922)
            · exact ok_root_4_10_9_b28_b20
            · exact ok_root_4_10_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13924)
            · exact ok_root_4_10_9_b28_b22
            · exact ok_root_4_10_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13958)
            · exact ok_root_4_10_9_b28_b24
            · exact ok_root_4_10_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13992)
            · exact ok_root_4_10_9_b28_b26
            · exact ok_root_4_10_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13994)
            · exact ok_root_4_10_9_b28_b28
            · exact ok_root_4_10_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13996)
            · exact ok_root_4_10_9_b28_b30
            · exact ok_root_4_10_9_b28_b31

private theorem ok_root_4_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_10.l T5_9.r suffix13997 = some suffix14118 := by decide +kernel

private theorem ok_root_4_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_4.r T4_10.r T5_9.l suffix14118 = some suffix14119 := by decide +kernel

private theorem ok_root_4_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_4.r T4_10.r T5_9.r suffix14119 = some suffix14123 := by decide +kernel

private theorem ok_root_4_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_10.v).add T5_9.v) T1_6 T2_7 T3_4 T4_10 T5_9 suffix12297 = some suffix14123 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_10 T5_9 suffix12298 = some suffix14123
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12611)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12341)
            · exact ok_root_4_10_9_b0
            · exact ok_root_4_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12343)
            · exact ok_root_4_10_9_b2
            · exact ok_root_4_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12377)
            · exact ok_root_4_10_9_b4
            · exact ok_root_4_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
            · exact ok_root_4_10_9_b6
            · exact ok_root_4_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
            · exact ok_root_4_10_9_b8
            · exact ok_root_4_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12512)
            · exact ok_root_4_10_9_b10
            · exact ok_root_4_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12605)
            · exact ok_root_4_10_9_b12
            · exact ok_root_4_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12610)
            · exact ok_root_4_10_9_b14
            · exact ok_root_4_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12990)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12824)
            · exact ok_root_4_10_9_b16
            · exact ok_root_4_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
            · exact ok_root_4_10_9_b18
            · exact ok_root_4_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12985)
            · exact ok_root_4_10_9_b20
            · exact ok_root_4_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12990)
            · exact ok_root_4_10_9_b22
            · exact ok_root_4_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13495)
            · exact ok_root_4_10_9_b24
            · exact ok_root_4_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13609)
            · exact ok_root_4_10_9_b26
            · exact ok_root_4_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13997)
            · exact ok_root_4_10_9_b28
            · exact ok_root_4_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14119)
            · exact ok_root_4_10_9_b30
            · exact ok_root_4_10_9_b31

private theorem ok_root_4_10_10 : run_root_4_10 T5_10 suffix14123 = some suffix14126 := by decide +kernel

private theorem ok_root_4_10_11 : run_root_4_10 T5_11 suffix14126 = some suffix14126 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix11456 = some suffix14126 := by
  have h12 : allH [] run_root_4_10 suffix14126 = some suffix14126 := rfl
  have h11 := prepend (f := run_root_4_10) ok_root_4_10_11 h12
  have h10 := prepend (f := run_root_4_10) ok_root_4_10_10 h11
  have h9 := prepend (f := run_root_4_10) ok_root_4_10_9 h10
  have h8 := prepend (f := run_root_4_10) ok_root_4_10_8 h9
  have h7 := prepend (f := run_root_4_10) ok_root_4_10_7 h8
  have h6 := prepend (f := run_root_4_10) ok_root_4_10_6 h7
  have h5 := prepend (f := run_root_4_10) ok_root_4_10_5 h6
  have h4 := prepend (f := run_root_4_10) ok_root_4_10_4 h5
  have h3 := prepend (f := run_root_4_10) ok_root_4_10_3 h4
  have h2 := prepend (f := run_root_4_10) ok_root_4_10_2 h3
  have h1 := prepend (f := run_root_4_10) ok_root_4_10_1 h2
  have h0 := prepend (f := run_root_4_10) ok_root_4_10_0 h1
  exact h0

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14126 = some suffix14128 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix736 = some suffix14128 := by
  have h12 : allH [] run_root_4 suffix14128 = some suffix14128 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14128 = some suffix14177 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14177 = some suffix14187 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14187 = some suffix14200 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14200 = some suffix14231 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14231 = some suffix14250 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14250 = some suffix14257 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14257 = some suffix14266 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_7.v) T1_6 T2_7 L3 L4 L5 suffix0 = some suffix14266 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_7 L3 L4 L5 hs_6_7 = true := by
  rw [Replay06_07.original]
  exact Replay06_07.checked
#print axioms sub2_6_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
