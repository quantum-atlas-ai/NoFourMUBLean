import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_3.v).add v.v) T1_10 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_1.v).add v.v) T1_10 T2_3 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix45 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix45 = some suffix175 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix175 = some suffix351 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix351 = some suffix354 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix354 = some suffix357 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix357 = some suffix365 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix365 = some suffix369 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix369 = some suffix371 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix371 = some suffix372 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix372 = some suffix372 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix43 = some suffix372 := by
  have h12 : allH [] run_root_1 suffix372 = some suffix372 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix372 = some suffix418 := by decide +kernel

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_3.v).add v.v) T1_10 T2_3 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix418 = some suffix428 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix428 = some suffix661 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix661 = some suffix698 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix698 = some suffix699 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix699 = some suffix699 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix699 = some suffix701 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix701 = some suffix703 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix703 = some suffix705 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix705 = some suffix707 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix707 = some suffix708 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix708 = some suffix708 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix708 = some suffix709 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix418 = some suffix709 := by
  have h12 : allH [] run_root_3 suffix709 = some suffix709 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add v.v) T1_10 T2_3 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix709 = some suffix772 := by decide +kernel

private noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_1.v).add v.v) T1_10 T2_3 T3_4 T4_1 v

private theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix772 = some suffix772 := by decide +kernel

private theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix772 = some suffix772 := by decide +kernel

private theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix772 = some suffix772 := by decide +kernel

private theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix772 = some suffix774 := by decide +kernel

private theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.l suffix775 = some suffix876 := by decide +kernel

private theorem ok_root_4_1_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix877 = some suffix878 := by decide +kernel

private theorem ok_root_4_1_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix878 = some suffix879 := by decide +kernel

private theorem ok_root_4_1_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix879 = some suffix912 := by decide +kernel

private theorem ok_root_4_1_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix912 = some suffix941 := by decide +kernel

private theorem ok_root_4_1_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix941 = some suffix942 := by decide +kernel

private theorem ok_root_4_1_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix942 = some suffix943 := by decide +kernel

private theorem ok_root_4_1_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix943 = some suffix974 := by decide +kernel

private theorem ok_root_4_1_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix974 = some suffix995 := by decide +kernel

private theorem ok_root_4_1_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix995 = some suffix996 := by decide +kernel

private theorem ok_root_4_1_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix996 = some suffix997 := by decide +kernel

private theorem ok_root_4_1_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix997 = some suffix998 := by decide +kernel

private theorem ok_root_4_1_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix998 = some suffix999 := by decide +kernel

private theorem ok_root_4_1_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix999 = some suffix1000 := by decide +kernel

private theorem ok_root_4_1_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_4_1_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1001 = some suffix1017 := by decide +kernel

private theorem ok_root_4_1_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1017 = some suffix1036 := by decide +kernel

private theorem ok_root_4_1_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix1036 = some suffix1069 := by decide +kernel

private theorem ok_root_4_1_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix1069 = some suffix1098 := by decide +kernel

private theorem ok_root_4_1_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix1098 = some suffix1131 := by decide +kernel

private theorem ok_root_4_1_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix1131 = some suffix1164 := by decide +kernel

private theorem ok_root_4_1_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix1164 = some suffix1194 := by decide +kernel

private theorem ok_root_4_1_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix1194 = some suffix1220 := by decide +kernel

private theorem ok_root_4_1_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix1220 = some suffix1253 := by decide +kernel

private theorem ok_root_4_1_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix1253 = some suffix1286 := by decide +kernel

private theorem ok_root_4_1_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_4_1_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix1287 = some suffix1304 := by decide +kernel

private theorem ok_root_4_1_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix1304 = some suffix1337 := by decide +kernel

private theorem ok_root_4_1_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix1337 = some suffix1370 := by decide +kernel

private theorem ok_root_4_1_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix1370 = some suffix1381 := by decide +kernel

private theorem ok_root_4_1_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix1381 = some suffix1399 := by decide +kernel

private theorem ok_root_4_1_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix1399 = some suffix1429 := by decide +kernel

private theorem ok_root_4_1_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix1429 = some suffix1462 := by decide +kernel

private theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.r suffix876 = some suffix1462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.l T4_1.l T5_4.r suffix877 = some suffix1462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
            · exact ok_root_4_1_4_b1_b0
            · exact ok_root_4_1_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_4_1_4_b1_b2
            · exact ok_root_4_1_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
            · exact ok_root_4_1_4_b1_b4
            · exact ok_root_4_1_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
            · exact ok_root_4_1_4_b1_b6
            · exact ok_root_4_1_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_4_1_4_b1_b8
            · exact ok_root_4_1_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_4_1_4_b1_b10
            · exact ok_root_4_1_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_4_1_4_b1_b12
            · exact ok_root_4_1_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_4_1_4_b1_b14
            · exact ok_root_4_1_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_4_1_4_b1_b16
            · exact ok_root_4_1_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
            · exact ok_root_4_1_4_b1_b18
            · exact ok_root_4_1_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_4_1_4_b1_b20
            · exact ok_root_4_1_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_4_1_4_b1_b22
            · exact ok_root_4_1_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
            · exact ok_root_4_1_4_b1_b24
            · exact ok_root_4_1_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
            · exact ok_root_4_1_4_b1_b26
            · exact ok_root_4_1_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_4_1_4_b1_b28
            · exact ok_root_4_1_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_4_1_4_b1_b30
            · exact ok_root_4_1_4_b1_b31

private theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.l suffix1462 = some suffix1606 := by decide +kernel

private theorem ok_root_4_1_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1607 = some suffix1640 := by decide +kernel

private theorem ok_root_4_1_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix1640 = some suffix1672 := by decide +kernel

private theorem ok_root_4_1_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix1672 = some suffix1698 := by decide +kernel

private theorem ok_root_4_1_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix1698 = some suffix1712 := by decide +kernel

private theorem ok_root_4_1_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix1712 = some suffix1745 := by decide +kernel

private theorem ok_root_4_1_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix1745 = some suffix1776 := by decide +kernel

private theorem ok_root_4_1_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix1776 = some suffix1809 := by decide +kernel

private theorem ok_root_4_1_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix1809 = some suffix1836 := by decide +kernel

private theorem ok_root_4_1_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix1836 = some suffix1837 := by decide +kernel

private theorem ok_root_4_1_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix1837 = some suffix1870 := by decide +kernel

private theorem ok_root_4_1_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix1870 = some suffix1871 := by decide +kernel

private theorem ok_root_4_1_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix1871 = some suffix1872 := by decide +kernel

private theorem ok_root_4_1_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix1872 = some suffix1902 := by decide +kernel

private theorem ok_root_4_1_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix1902 = some suffix1934 := by decide +kernel

private theorem ok_root_4_1_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix1934 = some suffix1964 := by decide +kernel

private theorem ok_root_4_1_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix1964 = some suffix1997 := by decide +kernel

private theorem ok_root_4_1_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix1997 = some suffix2030 := by decide +kernel

private theorem ok_root_4_1_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix2030 = some suffix2063 := by decide +kernel

private theorem ok_root_4_1_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix2063 = some suffix2096 := by decide +kernel

private theorem ok_root_4_1_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix2096 = some suffix2128 := by decide +kernel

private theorem ok_root_4_1_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix2128 = some suffix2161 := by decide +kernel

private theorem ok_root_4_1_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix2161 = some suffix2194 := by decide +kernel

private theorem ok_root_4_1_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix2194 = some suffix2227 := by decide +kernel

private theorem ok_root_4_1_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix2227 = some suffix2260 := by decide +kernel

private theorem ok_root_4_1_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix2260 = some suffix2293 := by decide +kernel

private theorem ok_root_4_1_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix2293 = some suffix2326 := by decide +kernel

private theorem ok_root_4_1_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix2326 = some suffix2359 := by decide +kernel

private theorem ok_root_4_1_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix2359 = some suffix2392 := by decide +kernel

private theorem ok_root_4_1_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix2392 = some suffix2425 := by decide +kernel

private theorem ok_root_4_1_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix2425 = some suffix2458 := by decide +kernel

private theorem ok_root_4_1_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix2458 = some suffix2491 := by decide +kernel

private theorem ok_root_4_1_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix2491 = some suffix2524 := by decide +kernel

private theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.r suffix1606 = some suffix2524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.l T4_1.r T5_4.r suffix1607 = some suffix2524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
            · exact ok_root_4_1_4_b3_b0
            · exact ok_root_4_1_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_4_1_4_b3_b2
            · exact ok_root_4_1_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1745)
            · exact ok_root_4_1_4_b3_b4
            · exact ok_root_4_1_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_4_1_4_b3_b6
            · exact ok_root_4_1_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_4_1_4_b3_b8
            · exact ok_root_4_1_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
            · exact ok_root_4_1_4_b3_b10
            · exact ok_root_4_1_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_4_1_4_b3_b12
            · exact ok_root_4_1_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_4_1_4_b3_b14
            · exact ok_root_4_1_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_4_1_4_b3_b16
            · exact ok_root_4_1_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
            · exact ok_root_4_1_4_b3_b18
            · exact ok_root_4_1_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_4_1_4_b3_b20
            · exact ok_root_4_1_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_4_1_4_b3_b22
            · exact ok_root_4_1_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2293)
            · exact ok_root_4_1_4_b3_b24
            · exact ok_root_4_1_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2359)
            · exact ok_root_4_1_4_b3_b26
            · exact ok_root_4_1_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
            · exact ok_root_4_1_4_b3_b28
            · exact ok_root_4_1_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2491)
            · exact ok_root_4_1_4_b3_b30
            · exact ok_root_4_1_4_b3_b31

private theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.l suffix2524 = some suffix2529 := by decide +kernel

private theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_4.r suffix2529 = some suffix2647 := by decide +kernel

private theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.l suffix2647 = some suffix2656 := by decide +kernel

private theorem ok_root_4_1_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix2657 = some suffix2658 := by decide +kernel

private theorem ok_root_4_1_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix2658 = some suffix2667 := by decide +kernel

private theorem ok_root_4_1_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix2667 = some suffix2668 := by decide +kernel

private theorem ok_root_4_1_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix2668 = some suffix2678 := by decide +kernel

private theorem ok_root_4_1_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_4_1_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_4_1_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_4_1_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_4_1_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix2678 = some suffix2679 := by decide +kernel

private theorem ok_root_4_1_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix2679 = some suffix2680 := by decide +kernel

private theorem ok_root_4_1_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix2680 = some suffix2691 := by decide +kernel

private theorem ok_root_4_1_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix2691 = some suffix2692 := by decide +kernel

private theorem ok_root_4_1_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix2692 = some suffix2692 := by decide +kernel

private theorem ok_root_4_1_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix2692 = some suffix2692 := by decide +kernel

private theorem ok_root_4_1_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix2692 = some suffix2692 := by decide +kernel

private theorem ok_root_4_1_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix2692 = some suffix2693 := by decide +kernel

private theorem ok_root_4_1_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_4_1_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix2726 = some suffix2757 := by decide +kernel

private theorem ok_root_4_1_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix2757 = some suffix2789 := by decide +kernel

private theorem ok_root_4_1_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix2789 = some suffix2821 := by decide +kernel

private theorem ok_root_4_1_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix2821 = some suffix2822 := by decide +kernel

private theorem ok_root_4_1_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix2822 = some suffix2823 := by decide +kernel

private theorem ok_root_4_1_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix2823 = some suffix2824 := by decide +kernel

private theorem ok_root_4_1_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix2824 = some suffix2825 := by decide +kernel

private theorem ok_root_4_1_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix2825 = some suffix2856 := by decide +kernel

private theorem ok_root_4_1_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix2856 = some suffix2889 := by decide +kernel

private theorem ok_root_4_1_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix2889 = some suffix2920 := by decide +kernel

private theorem ok_root_4_1_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix2920 = some suffix2953 := by decide +kernel

private theorem ok_root_4_1_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix2953 = some suffix2954 := by decide +kernel

private theorem ok_root_4_1_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix2954 = some suffix2955 := by decide +kernel

private theorem ok_root_4_1_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix2955 = some suffix2956 := by decide +kernel

private theorem ok_root_4_1_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.l.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix2956 = some suffix2957 := by decide +kernel

private theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.r suffix2656 = some suffix2957 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.r T4_1.r T5_4.r suffix2657 = some suffix2957
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_4_1_4_b7_b0
            · exact ok_root_4_1_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2668)
            · exact ok_root_4_1_4_b7_b2
            · exact ok_root_4_1_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_4_1_4_b7_b4
            · exact ok_root_4_1_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_4_1_4_b7_b6
            · exact ok_root_4_1_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2679)
            · exact ok_root_4_1_4_b7_b8
            · exact ok_root_4_1_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2691)
            · exact ok_root_4_1_4_b7_b10
            · exact ok_root_4_1_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_4_1_4_b7_b12
            · exact ok_root_4_1_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2692)
            · exact ok_root_4_1_4_b7_b14
            · exact ok_root_4_1_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_4_1_4_b7_b16
            · exact ok_root_4_1_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2789)
            · exact ok_root_4_1_4_b7_b18
            · exact ok_root_4_1_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
            · exact ok_root_4_1_4_b7_b20
            · exact ok_root_4_1_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2824)
            · exact ok_root_4_1_4_b7_b22
            · exact ok_root_4_1_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_4_1_4_b7_b24
            · exact ok_root_4_1_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
            · exact ok_root_4_1_4_b7_b26
            · exact ok_root_4_1_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
            · exact ok_root_4_1_4_b7_b28
            · exact ok_root_4_1_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_4_1_4_b7_b30
            · exact ok_root_4_1_4_b7_b31

private theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.l suffix2957 = some suffix2958 := by decide +kernel

private theorem ok_root_4_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_4.r suffix2958 = some suffix2990 := by decide +kernel

private theorem ok_root_4_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.l suffix2990 = some suffix2993 := by decide +kernel

private theorem ok_root_4_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_4.r suffix2993 = some suffix3166 := by decide +kernel

private theorem ok_root_4_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.l suffix3166 = some suffix3166 := by decide +kernel

private theorem ok_root_4_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_4.r suffix3166 = some suffix3169 := by decide +kernel

private theorem ok_root_4_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.l suffix3169 = some suffix3170 := by decide +kernel

private theorem ok_root_4_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_4.r suffix3170 = some suffix3242 := by decide +kernel

private theorem ok_root_4_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.l suffix3242 = some suffix3344 := by decide +kernel

private theorem ok_root_4_1_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix3345 = some suffix3378 := by decide +kernel

private theorem ok_root_4_1_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix3378 = some suffix3410 := by decide +kernel

private theorem ok_root_4_1_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix3410 = some suffix3443 := by decide +kernel

private theorem ok_root_4_1_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix3443 = some suffix3476 := by decide +kernel

private theorem ok_root_4_1_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix3476 = some suffix3509 := by decide +kernel

private theorem ok_root_4_1_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix3509 = some suffix3542 := by decide +kernel

private theorem ok_root_4_1_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix3542 = some suffix3575 := by decide +kernel

private theorem ok_root_4_1_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix3575 = some suffix3608 := by decide +kernel

private theorem ok_root_4_1_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix3608 = some suffix3629 := by decide +kernel

private theorem ok_root_4_1_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix3629 = some suffix3656 := by decide +kernel

private theorem ok_root_4_1_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix3656 = some suffix3689 := by decide +kernel

private theorem ok_root_4_1_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix3689 = some suffix3722 := by decide +kernel

private theorem ok_root_4_1_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix3722 = some suffix3748 := by decide +kernel

private theorem ok_root_4_1_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix3748 = some suffix3780 := by decide +kernel

private theorem ok_root_4_1_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_4_1_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix3813 = some suffix3846 := by decide +kernel

private theorem ok_root_4_1_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.l suffix3846 = some suffix3863 := by decide +kernel

private theorem ok_root_4_1_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_4.r.r suffix3863 = some suffix3880 := by decide +kernel

private theorem ok_root_4_1_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.l suffix3880 = some suffix3908 := by decide +kernel

private theorem ok_root_4_1_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_4.r.r suffix3908 = some suffix3940 := by decide +kernel

private theorem ok_root_4_1_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.l suffix3940 = some suffix3969 := by decide +kernel

private theorem ok_root_4_1_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_4.r.r suffix3969 = some suffix3999 := by decide +kernel

private theorem ok_root_4_1_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.l suffix3999 = some suffix4032 := by decide +kernel

private theorem ok_root_4_1_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_4.r.r suffix4032 = some suffix4065 := by decide +kernel

private theorem ok_root_4_1_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.l suffix4065 = some suffix4066 := by decide +kernel

private theorem ok_root_4_1_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_4.r.r suffix4066 = some suffix4083 := by decide +kernel

private theorem ok_root_4_1_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.l suffix4083 = some suffix4107 := by decide +kernel

private theorem ok_root_4_1_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_4.r.r suffix4107 = some suffix4140 := by decide +kernel

private theorem ok_root_4_1_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.l suffix4140 = some suffix4163 := by decide +kernel

private theorem ok_root_4_1_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_4.r.r suffix4163 = some suffix4196 := by decide +kernel

private theorem ok_root_4_1_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.l suffix4196 = some suffix4229 := by decide +kernel

private theorem ok_root_4_1_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_4.r.r suffix4229 = some suffix4262 := by decide +kernel

private theorem ok_root_4_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.r suffix3344 = some suffix4262 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.l T4_1.l T5_4.r suffix3345 = some suffix4262
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
            · exact ok_root_4_1_4_b17_b0
            · exact ok_root_4_1_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
            · exact ok_root_4_1_4_b17_b2
            · exact ok_root_4_1_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_4_1_4_b17_b4
            · exact ok_root_4_1_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_4_1_4_b17_b6
            · exact ok_root_4_1_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
            · exact ok_root_4_1_4_b17_b8
            · exact ok_root_4_1_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
            · exact ok_root_4_1_4_b17_b10
            · exact ok_root_4_1_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_4_1_4_b17_b12
            · exact ok_root_4_1_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_4_1_4_b17_b14
            · exact ok_root_4_1_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
            · exact ok_root_4_1_4_b17_b16
            · exact ok_root_4_1_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_4_1_4_b17_b18
            · exact ok_root_4_1_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3969)
            · exact ok_root_4_1_4_b17_b20
            · exact ok_root_4_1_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
            · exact ok_root_4_1_4_b17_b22
            · exact ok_root_4_1_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
            · exact ok_root_4_1_4_b17_b24
            · exact ok_root_4_1_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
            · exact ok_root_4_1_4_b17_b26
            · exact ok_root_4_1_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_4_1_4_b17_b28
            · exact ok_root_4_1_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_4_1_4_b17_b30
            · exact ok_root_4_1_4_b17_b31

private theorem ok_root_4_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_4.l suffix4262 = some suffix4333 := by decide +kernel

private theorem ok_root_4_1_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_4_1_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix4367 = some suffix4400 := by decide +kernel

private theorem ok_root_4_1_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix4400 = some suffix4429 := by decide +kernel

private theorem ok_root_4_1_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix4429 = some suffix4462 := by decide +kernel

private theorem ok_root_4_1_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix4462 = some suffix4495 := by decide +kernel

private theorem ok_root_4_1_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix4495 = some suffix4528 := by decide +kernel

private theorem ok_root_4_1_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix4528 = some suffix4561 := by decide +kernel

private theorem ok_root_4_1_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix4561 = some suffix4594 := by decide +kernel

private theorem ok_root_4_1_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix4594 = some suffix4627 := by decide +kernel

private theorem ok_root_4_1_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix4627 = some suffix4660 := by decide +kernel

private theorem ok_root_4_1_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix4660 = some suffix4689 := by decide +kernel

private theorem ok_root_4_1_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix4689 = some suffix4722 := by decide +kernel

private theorem ok_root_4_1_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix4722 = some suffix4755 := by decide +kernel

private theorem ok_root_4_1_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix4755 = some suffix4788 := by decide +kernel

private theorem ok_root_4_1_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix4788 = some suffix4821 := by decide +kernel

private theorem ok_root_4_1_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix4821 = some suffix4854 := by decide +kernel

private theorem ok_root_4_1_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.l suffix4854 = some suffix4874 := by decide +kernel

private theorem ok_root_4_1_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_4.r.r suffix4874 = some suffix4907 := by decide +kernel

private theorem ok_root_4_1_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.l suffix4907 = some suffix4917 := by decide +kernel

private theorem ok_root_4_1_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_4.r.r suffix4917 = some suffix4940 := by decide +kernel

private theorem ok_root_4_1_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.l suffix4940 = some suffix4973 := by decide +kernel

private theorem ok_root_4_1_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_4.r.r suffix4973 = some suffix5006 := by decide +kernel

private theorem ok_root_4_1_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.l suffix5006 = some suffix5030 := by decide +kernel

private theorem ok_root_4_1_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_4.r.r suffix5030 = some suffix5063 := by decide +kernel

private theorem ok_root_4_1_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.l suffix5063 = some suffix5087 := by decide +kernel

private theorem ok_root_4_1_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_4.r.r suffix5087 = some suffix5120 := by decide +kernel

private theorem ok_root_4_1_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.l suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_4_1_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_4.r.r suffix5121 = some suffix5152 := by decide +kernel

private theorem ok_root_4_1_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.l suffix5152 = some suffix5185 := by decide +kernel

private theorem ok_root_4_1_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.l T5_4.r.r suffix5185 = some suffix5218 := by decide +kernel

private theorem ok_root_4_1_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.l suffix5218 = some suffix5246 := by decide +kernel

private theorem ok_root_4_1_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.r T5_4.r.r suffix5246 = some suffix5279 := by decide +kernel

private theorem ok_root_4_1_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_4.r suffix4333 = some suffix5279 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.l T4_1.r T5_4.r suffix4334 = some suffix5279
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
            · exact ok_root_4_1_4_b19_b0
            · exact ok_root_4_1_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
            · exact ok_root_4_1_4_b19_b2
            · exact ok_root_4_1_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
            · exact ok_root_4_1_4_b19_b4
            · exact ok_root_4_1_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
            · exact ok_root_4_1_4_b19_b6
            · exact ok_root_4_1_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4627)
            · exact ok_root_4_1_4_b19_b8
            · exact ok_root_4_1_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4689)
            · exact ok_root_4_1_4_b19_b10
            · exact ok_root_4_1_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4755)
            · exact ok_root_4_1_4_b19_b12
            · exact ok_root_4_1_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_4_1_4_b19_b14
            · exact ok_root_4_1_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
            · exact ok_root_4_1_4_b19_b16
            · exact ok_root_4_1_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
            · exact ok_root_4_1_4_b19_b18
            · exact ok_root_4_1_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
            · exact ok_root_4_1_4_b19_b20
            · exact ok_root_4_1_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5030)
            · exact ok_root_4_1_4_b19_b22
            · exact ok_root_4_1_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5087)
            · exact ok_root_4_1_4_b19_b24
            · exact ok_root_4_1_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_4_1_4_b19_b26
            · exact ok_root_4_1_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
            · exact ok_root_4_1_4_b19_b28
            · exact ok_root_4_1_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_4_1_4_b19_b30
            · exact ok_root_4_1_4_b19_b31

private theorem ok_root_4_1_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_1.l T5_4.l suffix5279 = some suffix5289 := by decide +kernel

private theorem ok_root_4_1_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.l.l T5_4.r.l suffix5290 = some suffix5313 := by decide +kernel

private theorem ok_root_4_1_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.l.l T5_4.r.r suffix5313 = some suffix5335 := by decide +kernel

private theorem ok_root_4_1_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.l.r T5_4.r.l suffix5335 = some suffix5368 := by decide +kernel

private theorem ok_root_4_1_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.l.r T5_4.r.r suffix5368 = some suffix5401 := by decide +kernel

private theorem ok_root_4_1_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.l.l T5_4.r.l suffix5401 = some suffix5402 := by decide +kernel

private theorem ok_root_4_1_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.l.l T5_4.r.r suffix5402 = some suffix5403 := by decide +kernel

private theorem ok_root_4_1_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.l.r T5_4.r.l suffix5403 = some suffix5404 := by decide +kernel

private theorem ok_root_4_1_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.l.r T5_4.r.r suffix5404 = some suffix5405 := by decide +kernel

private theorem ok_root_4_1_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.l.l T5_4.r.l suffix5405 = some suffix5415 := by decide +kernel

private theorem ok_root_4_1_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.l.l T5_4.r.r suffix5415 = some suffix5433 := by decide +kernel

private theorem ok_root_4_1_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.l.r T5_4.r.l suffix5433 = some suffix5463 := by decide +kernel

private theorem ok_root_4_1_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.l.r T5_4.r.r suffix5463 = some suffix5496 := by decide +kernel

private theorem ok_root_4_1_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.l.l T5_4.r.l suffix5496 = some suffix5496 := by decide +kernel

private theorem ok_root_4_1_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.l.l T5_4.r.r suffix5496 = some suffix5497 := by decide +kernel

private theorem ok_root_4_1_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.l.r T5_4.r.l suffix5497 = some suffix5498 := by decide +kernel

private theorem ok_root_4_1_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.l.r T5_4.r.r suffix5498 = some suffix5499 := by decide +kernel

private theorem ok_root_4_1_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.l.l T5_4.r.l suffix5499 = some suffix5519 := by decide +kernel

private theorem ok_root_4_1_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.l.l T5_4.r.r suffix5519 = some suffix5543 := by decide +kernel

private theorem ok_root_4_1_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.l.r T5_4.r.l suffix5543 = some suffix5575 := by decide +kernel

private theorem ok_root_4_1_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.l.r T5_4.r.r suffix5575 = some suffix5608 := by decide +kernel

private theorem ok_root_4_1_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.l.l T5_4.r.l suffix5608 = some suffix5609 := by decide +kernel

private theorem ok_root_4_1_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.l.l T5_4.r.r suffix5609 = some suffix5610 := by decide +kernel

private theorem ok_root_4_1_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.l.r T5_4.r.l suffix5610 = some suffix5611 := by decide +kernel

private theorem ok_root_4_1_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.l.r T5_4.r.r suffix5611 = some suffix5612 := by decide +kernel

private theorem ok_root_4_1_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.l.l T5_4.r.l suffix5612 = some suffix5624 := by decide +kernel

private theorem ok_root_4_1_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.l.l T5_4.r.r suffix5624 = some suffix5649 := by decide +kernel

private theorem ok_root_4_1_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.l.r T5_4.r.l suffix5649 = some suffix5680 := by decide +kernel

private theorem ok_root_4_1_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.l.r T5_4.r.r suffix5680 = some suffix5713 := by decide +kernel

private theorem ok_root_4_1_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.l.l T5_4.r.l suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_4_1_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.l.l T5_4.r.r suffix5714 = some suffix5715 := by decide +kernel

private theorem ok_root_4_1_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.l.r T5_4.r.l suffix5715 = some suffix5716 := by decide +kernel

private theorem ok_root_4_1_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.l.r T5_4.r.r suffix5716 = some suffix5717 := by decide +kernel

private theorem ok_root_4_1_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_1.l T5_4.r suffix5289 = some suffix5717 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.r T4_1.l T5_4.r suffix5290 = some suffix5717
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_4_1_4_b21_b0
            · exact ok_root_4_1_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5368)
            · exact ok_root_4_1_4_b21_b2
            · exact ok_root_4_1_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_4_1_4_b21_b4
            · exact ok_root_4_1_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_4_1_4_b21_b6
            · exact ok_root_4_1_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
            · exact ok_root_4_1_4_b21_b8
            · exact ok_root_4_1_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
            · exact ok_root_4_1_4_b21_b10
            · exact ok_root_4_1_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5496)
            · exact ok_root_4_1_4_b21_b12
            · exact ok_root_4_1_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5498)
            · exact ok_root_4_1_4_b21_b14
            · exact ok_root_4_1_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5519)
            · exact ok_root_4_1_4_b21_b16
            · exact ok_root_4_1_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
            · exact ok_root_4_1_4_b21_b18
            · exact ok_root_4_1_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5609)
            · exact ok_root_4_1_4_b21_b20
            · exact ok_root_4_1_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
            · exact ok_root_4_1_4_b21_b22
            · exact ok_root_4_1_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5624)
            · exact ok_root_4_1_4_b21_b24
            · exact ok_root_4_1_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5680)
            · exact ok_root_4_1_4_b21_b26
            · exact ok_root_4_1_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
            · exact ok_root_4_1_4_b21_b28
            · exact ok_root_4_1_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_4_1_4_b21_b30
            · exact ok_root_4_1_4_b21_b31

private theorem ok_root_4_1_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_1.r T5_4.l suffix5717 = some suffix5727 := by decide +kernel

private theorem ok_root_4_1_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix5728 = some suffix5761 := by decide +kernel

private theorem ok_root_4_1_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix5761 = some suffix5794 := by decide +kernel

private theorem ok_root_4_1_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix5794 = some suffix5823 := by decide +kernel

private theorem ok_root_4_1_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix5823 = some suffix5856 := by decide +kernel

private theorem ok_root_4_1_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix5856 = some suffix5857 := by decide +kernel

private theorem ok_root_4_1_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix5857 = some suffix5858 := by decide +kernel

private theorem ok_root_4_1_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix5858 = some suffix5859 := by decide +kernel

private theorem ok_root_4_1_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix5859 = some suffix5860 := by decide +kernel

private theorem ok_root_4_1_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix5860 = some suffix5893 := by decide +kernel

private theorem ok_root_4_1_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix5893 = some suffix5926 := by decide +kernel

private theorem ok_root_4_1_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix5926 = some suffix5959 := by decide +kernel

private theorem ok_root_4_1_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix5959 = some suffix5992 := by decide +kernel

private theorem ok_root_4_1_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix5992 = some suffix5993 := by decide +kernel

private theorem ok_root_4_1_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix5993 = some suffix5994 := by decide +kernel

private theorem ok_root_4_1_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix5994 = some suffix5995 := by decide +kernel

private theorem ok_root_4_1_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix5995 = some suffix5996 := by decide +kernel

private theorem ok_root_4_1_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.l suffix5996 = some suffix6028 := by decide +kernel

private theorem ok_root_4_1_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.l T5_4.r.r suffix6028 = some suffix6061 := by decide +kernel

private theorem ok_root_4_1_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.l suffix6061 = some suffix6077 := by decide +kernel

private theorem ok_root_4_1_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.r T5_4.r.r suffix6077 = some suffix6107 := by decide +kernel

private theorem ok_root_4_1_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.l suffix6107 = some suffix6108 := by decide +kernel

private theorem ok_root_4_1_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.l T5_4.r.r suffix6108 = some suffix6109 := by decide +kernel

private theorem ok_root_4_1_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.l suffix6109 = some suffix6110 := by decide +kernel

private theorem ok_root_4_1_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.r T5_4.r.r suffix6110 = some suffix6111 := by decide +kernel

private theorem ok_root_4_1_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.l suffix6111 = some suffix6144 := by decide +kernel

private theorem ok_root_4_1_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.l T5_4.r.r suffix6144 = some suffix6177 := by decide +kernel

private theorem ok_root_4_1_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.l suffix6177 = some suffix6205 := by decide +kernel

private theorem ok_root_4_1_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.r T5_4.r.r suffix6205 = some suffix6238 := by decide +kernel

private theorem ok_root_4_1_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.l suffix6238 = some suffix6239 := by decide +kernel

private theorem ok_root_4_1_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.l T5_4.r.r suffix6239 = some suffix6240 := by decide +kernel

private theorem ok_root_4_1_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.l suffix6240 = some suffix6241 := by decide +kernel

private theorem ok_root_4_1_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.r T5_4.r.r suffix6241 = some suffix6242 := by decide +kernel

private theorem ok_root_4_1_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_1.r T5_4.r suffix5727 = some suffix6242 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.r T4_1.r T5_4.r suffix5728 = some suffix6242
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5996)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5860)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
            · exact ok_root_4_1_4_b23_b0
            · exact ok_root_4_1_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5823)
            · exact ok_root_4_1_4_b23_b2
            · exact ok_root_4_1_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5857)
            · exact ok_root_4_1_4_b23_b4
            · exact ok_root_4_1_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5859)
            · exact ok_root_4_1_4_b23_b6
            · exact ok_root_4_1_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_4_1_4_b23_b8
            · exact ok_root_4_1_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_4_1_4_b23_b10
            · exact ok_root_4_1_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5993)
            · exact ok_root_4_1_4_b23_b12
            · exact ok_root_4_1_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5995)
            · exact ok_root_4_1_4_b23_b14
            · exact ok_root_4_1_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6028)
            · exact ok_root_4_1_4_b23_b16
            · exact ok_root_4_1_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_4_1_4_b23_b18
            · exact ok_root_4_1_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_4_1_4_b23_b20
            · exact ok_root_4_1_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
            · exact ok_root_4_1_4_b23_b22
            · exact ok_root_4_1_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6144)
            · exact ok_root_4_1_4_b23_b24
            · exact ok_root_4_1_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
            · exact ok_root_4_1_4_b23_b26
            · exact ok_root_4_1_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6239)
            · exact ok_root_4_1_4_b23_b28
            · exact ok_root_4_1_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6241)
            · exact ok_root_4_1_4_b23_b30
            · exact ok_root_4_1_4_b23_b31

private theorem ok_root_4_1_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_1.l T5_4.l suffix6242 = some suffix6243 := by decide +kernel

private theorem ok_root_4_1_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_1.l T5_4.r suffix6243 = some suffix6395 := by decide +kernel

private theorem ok_root_4_1_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_1.r T5_4.l suffix6395 = some suffix6396 := by decide +kernel

private theorem ok_root_4_1_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.l T5_4.r.l suffix6397 = some suffix6398 := by decide +kernel

private theorem ok_root_4_1_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.l T5_4.r.r suffix6398 = some suffix6431 := by decide +kernel

private theorem ok_root_4_1_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.r T5_4.r.l suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_4_1_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.r T5_4.r.r suffix6432 = some suffix6465 := by decide +kernel

private theorem ok_root_4_1_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.l T5_4.r.l suffix6465 = some suffix6466 := by decide +kernel

private theorem ok_root_4_1_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.l T5_4.r.r suffix6466 = some suffix6499 := by decide +kernel

private theorem ok_root_4_1_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.r T5_4.r.l suffix6499 = some suffix6500 := by decide +kernel

private theorem ok_root_4_1_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.r T5_4.r.r suffix6500 = some suffix6533 := by decide +kernel

private theorem ok_root_4_1_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.l T5_4.r.l suffix6533 = some suffix6533 := by decide +kernel

private theorem ok_root_4_1_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.l T5_4.r.r suffix6533 = some suffix6534 := by decide +kernel

private theorem ok_root_4_1_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.r T5_4.r.l suffix6534 = some suffix6534 := by decide +kernel

private theorem ok_root_4_1_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.r T5_4.r.r suffix6534 = some suffix6535 := by decide +kernel

private theorem ok_root_4_1_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.l T5_4.r.l suffix6535 = some suffix6536 := by decide +kernel

private theorem ok_root_4_1_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.l T5_4.r.r suffix6536 = some suffix6537 := by decide +kernel

private theorem ok_root_4_1_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.r T5_4.r.l suffix6537 = some suffix6538 := by decide +kernel

private theorem ok_root_4_1_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.r T5_4.r.r suffix6538 = some suffix6539 := by decide +kernel

private theorem ok_root_4_1_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.l T5_4.r.l suffix6539 = some suffix6540 := by decide +kernel

private theorem ok_root_4_1_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.l T5_4.r.r suffix6540 = some suffix6571 := by decide +kernel

private theorem ok_root_4_1_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.r T5_4.r.l suffix6571 = some suffix6572 := by decide +kernel

private theorem ok_root_4_1_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.r T5_4.r.r suffix6572 = some suffix6597 := by decide +kernel

private theorem ok_root_4_1_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.l T5_4.r.l suffix6597 = some suffix6598 := by decide +kernel

private theorem ok_root_4_1_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.l T5_4.r.r suffix6598 = some suffix6631 := by decide +kernel

private theorem ok_root_4_1_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.r T5_4.r.l suffix6631 = some suffix6632 := by decide +kernel

private theorem ok_root_4_1_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.r T5_4.r.r suffix6632 = some suffix6665 := by decide +kernel

private theorem ok_root_4_1_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.l T5_4.r.l suffix6665 = some suffix6665 := by decide +kernel

private theorem ok_root_4_1_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.l T5_4.r.r suffix6665 = some suffix6666 := by decide +kernel

private theorem ok_root_4_1_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.r T5_4.r.l suffix6666 = some suffix6666 := by decide +kernel

private theorem ok_root_4_1_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.r T5_4.r.r suffix6666 = some suffix6667 := by decide +kernel

private theorem ok_root_4_1_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.l T5_4.r.l suffix6667 = some suffix6668 := by decide +kernel

private theorem ok_root_4_1_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.l T5_4.r.r suffix6668 = some suffix6669 := by decide +kernel

private theorem ok_root_4_1_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.r T5_4.r.l suffix6669 = some suffix6670 := by decide +kernel

private theorem ok_root_4_1_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_4.r.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.r T5_4.r.r suffix6670 = some suffix6671 := by decide +kernel

private theorem ok_root_4_1_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_1.r T5_4.r suffix6396 = some suffix6671 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.l T4_1.r T5_4.r suffix6397 = some suffix6671
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6398)
            · exact ok_root_4_1_4_b27_b0
            · exact ok_root_4_1_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_4_1_4_b27_b2
            · exact ok_root_4_1_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6466)
            · exact ok_root_4_1_4_b27_b4
            · exact ok_root_4_1_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6500)
            · exact ok_root_4_1_4_b27_b6
            · exact ok_root_4_1_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_4_1_4_b27_b8
            · exact ok_root_4_1_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_4_1_4_b27_b10
            · exact ok_root_4_1_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6536)
            · exact ok_root_4_1_4_b27_b12
            · exact ok_root_4_1_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6538)
            · exact ok_root_4_1_4_b27_b14
            · exact ok_root_4_1_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
            · exact ok_root_4_1_4_b27_b16
            · exact ok_root_4_1_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6572)
            · exact ok_root_4_1_4_b27_b18
            · exact ok_root_4_1_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_4_1_4_b27_b20
            · exact ok_root_4_1_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
            · exact ok_root_4_1_4_b27_b22
            · exact ok_root_4_1_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
            · exact ok_root_4_1_4_b27_b24
            · exact ok_root_4_1_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6666)
            · exact ok_root_4_1_4_b27_b26
            · exact ok_root_4_1_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6668)
            · exact ok_root_4_1_4_b27_b28
            · exact ok_root_4_1_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6670)
            · exact ok_root_4_1_4_b27_b30
            · exact ok_root_4_1_4_b27_b31

private theorem ok_root_4_1_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_1.l T5_4.l suffix6671 = some suffix6672 := by decide +kernel

private theorem ok_root_4_1_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_1.l T5_4.r suffix6672 = some suffix6753 := by decide +kernel

private theorem ok_root_4_1_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_4.l suffix6753 = some suffix6754 := by decide +kernel

private theorem ok_root_4_1_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_4.r suffix6754 = some suffix6911 := by decide +kernel

private theorem ok_root_4_1_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_4.v) T1_10 T2_3 T3_4 T4_1 T5_4 suffix774 = some suffix6911 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_1 T5_4 suffix775 = some suffix6911
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
            · exact ok_root_4_1_4_b0
            · exact ok_root_4_1_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
            · exact ok_root_4_1_4_b2
            · exact ok_root_4_1_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
            · exact ok_root_4_1_4_b4
            · exact ok_root_4_1_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
            · exact ok_root_4_1_4_b6
            · exact ok_root_4_1_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_4_1_4_b8
            · exact ok_root_4_1_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
            · exact ok_root_4_1_4_b10
            · exact ok_root_4_1_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
            · exact ok_root_4_1_4_b12
            · exact ok_root_4_1_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
            · exact ok_root_4_1_4_b14
            · exact ok_root_4_1_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6242)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3344)
            · exact ok_root_4_1_4_b16
            · exact ok_root_4_1_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_4_1_4_b18
            · exact ok_root_4_1_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5289)
            · exact ok_root_4_1_4_b20
            · exact ok_root_4_1_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_4_1_4_b22
            · exact ok_root_4_1_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6243)
            · exact ok_root_4_1_4_b24
            · exact ok_root_4_1_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
            · exact ok_root_4_1_4_b26
            · exact ok_root_4_1_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
            · exact ok_root_4_1_4_b28
            · exact ok_root_4_1_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_4_1_4_b30
            · exact ok_root_4_1_4_b31

private theorem ok_root_4_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_5.l suffix6912 = some suffix7015 := by decide +kernel

private theorem ok_root_4_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_1.l T5_5.r suffix7015 = some suffix7016 := by decide +kernel

private theorem ok_root_4_1_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.l suffix7017 = some suffix7018 := by decide +kernel

private theorem ok_root_4_1_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.r suffix7018 = some suffix7018 := by decide +kernel

private theorem ok_root_4_1_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.l suffix7018 = some suffix7019 := by decide +kernel

private theorem ok_root_4_1_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.r suffix7019 = some suffix7019 := by decide +kernel

private theorem ok_root_4_1_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.l suffix7019 = some suffix7020 := by decide +kernel

private theorem ok_root_4_1_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.r suffix7020 = some suffix7020 := by decide +kernel

private theorem ok_root_4_1_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.l suffix7020 = some suffix7021 := by decide +kernel

private theorem ok_root_4_1_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.r suffix7021 = some suffix7021 := by decide +kernel

private theorem ok_root_4_1_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.l suffix7021 = some suffix7022 := by decide +kernel

private theorem ok_root_4_1_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.r suffix7022 = some suffix7023 := by decide +kernel

private theorem ok_root_4_1_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.l suffix7023 = some suffix7024 := by decide +kernel

private theorem ok_root_4_1_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.r suffix7024 = some suffix7025 := by decide +kernel

private theorem ok_root_4_1_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.l suffix7025 = some suffix7042 := by decide +kernel

private theorem ok_root_4_1_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.r suffix7042 = some suffix7043 := by decide +kernel

private theorem ok_root_4_1_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.l suffix7043 = some suffix7064 := by decide +kernel

private theorem ok_root_4_1_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.r suffix7064 = some suffix7065 := by decide +kernel

private theorem ok_root_4_1_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.l suffix7065 = some suffix7066 := by decide +kernel

private theorem ok_root_4_1_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.r suffix7066 = some suffix7067 := by decide +kernel

private theorem ok_root_4_1_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.l suffix7067 = some suffix7068 := by decide +kernel

private theorem ok_root_4_1_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.r suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_4_1_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.l suffix7069 = some suffix7100 := by decide +kernel

private theorem ok_root_4_1_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.r suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_4_1_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.l suffix7101 = some suffix7128 := by decide +kernel

private theorem ok_root_4_1_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.r suffix7128 = some suffix7129 := by decide +kernel

private theorem ok_root_4_1_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.l suffix7129 = some suffix7162 := by decide +kernel

private theorem ok_root_4_1_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.r suffix7162 = some suffix7163 := by decide +kernel

private theorem ok_root_4_1_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.l suffix7163 = some suffix7195 := by decide +kernel

private theorem ok_root_4_1_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.r suffix7195 = some suffix7196 := by decide +kernel

private theorem ok_root_4_1_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.l suffix7196 = some suffix7229 := by decide +kernel

private theorem ok_root_4_1_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.r suffix7229 = some suffix7248 := by decide +kernel

private theorem ok_root_4_1_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.l suffix7248 = some suffix7281 := by decide +kernel

private theorem ok_root_4_1_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.r suffix7281 = some suffix7301 := by decide +kernel

private theorem ok_root_4_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_5.l suffix7016 = some suffix7301 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.l T3_4.l T4_1.r T5_5.l suffix7017 = some suffix7301
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7018)
            · exact ok_root_4_1_5_b2_b0
            · exact ok_root_4_1_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
            · exact ok_root_4_1_5_b2_b2
            · exact ok_root_4_1_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7020)
            · exact ok_root_4_1_5_b2_b4
            · exact ok_root_4_1_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
            · exact ok_root_4_1_5_b2_b6
            · exact ok_root_4_1_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
            · exact ok_root_4_1_5_b2_b8
            · exact ok_root_4_1_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7024)
            · exact ok_root_4_1_5_b2_b10
            · exact ok_root_4_1_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
            · exact ok_root_4_1_5_b2_b12
            · exact ok_root_4_1_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7064)
            · exact ok_root_4_1_5_b2_b14
            · exact ok_root_4_1_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_4_1_5_b2_b16
            · exact ok_root_4_1_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_4_1_5_b2_b18
            · exact ok_root_4_1_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
            · exact ok_root_4_1_5_b2_b20
            · exact ok_root_4_1_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
            · exact ok_root_4_1_5_b2_b22
            · exact ok_root_4_1_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
            · exact ok_root_4_1_5_b2_b24
            · exact ok_root_4_1_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7195)
            · exact ok_root_4_1_5_b2_b26
            · exact ok_root_4_1_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7229)
            · exact ok_root_4_1_5_b2_b28
            · exact ok_root_4_1_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7281)
            · exact ok_root_4_1_5_b2_b30
            · exact ok_root_4_1_5_b2_b31

private theorem ok_root_4_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_1.r T5_5.r suffix7301 = some suffix7302 := by decide +kernel

private theorem ok_root_4_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_5.l suffix7302 = some suffix7317 := by decide +kernel

private theorem ok_root_4_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_1.l T5_5.r suffix7317 = some suffix7317 := by decide +kernel

private theorem ok_root_4_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_5.l suffix7317 = some suffix7431 := by decide +kernel

private theorem ok_root_4_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_1.r T5_5.r suffix7431 = some suffix7432 := by decide +kernel

private theorem ok_root_4_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_5.l suffix7432 = some suffix7467 := by decide +kernel

private theorem ok_root_4_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_1.l T5_5.r suffix7467 = some suffix7468 := by decide +kernel

private theorem ok_root_4_1_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix7469 = some suffix7470 := by decide +kernel

private theorem ok_root_4_1_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix7470 = some suffix7471 := by decide +kernel

private theorem ok_root_4_1_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix7471 = some suffix7472 := by decide +kernel

private theorem ok_root_4_1_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix7472 = some suffix7473 := by decide +kernel

private theorem ok_root_4_1_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix7473 = some suffix7474 := by decide +kernel

private theorem ok_root_4_1_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix7474 = some suffix7475 := by decide +kernel

private theorem ok_root_4_1_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix7475 = some suffix7476 := by decide +kernel

private theorem ok_root_4_1_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix7476 = some suffix7477 := by decide +kernel

private theorem ok_root_4_1_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_4_1_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix7477 = some suffix7477 := by decide +kernel

private theorem ok_root_4_1_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix7477 = some suffix7478 := by decide +kernel

private theorem ok_root_4_1_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix7478 = some suffix7478 := by decide +kernel

private theorem ok_root_4_1_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix7478 = some suffix7478 := by decide +kernel

private theorem ok_root_4_1_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix7478 = some suffix7478 := by decide +kernel

private theorem ok_root_4_1_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix7478 = some suffix7479 := by decide +kernel

private theorem ok_root_4_1_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix7479 = some suffix7480 := by decide +kernel

private theorem ok_root_4_1_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix7480 = some suffix7512 := by decide +kernel

private theorem ok_root_4_1_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix7512 = some suffix7527 := by decide +kernel

private theorem ok_root_4_1_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix7527 = some suffix7560 := by decide +kernel

private theorem ok_root_4_1_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix7560 = some suffix7581 := by decide +kernel

private theorem ok_root_4_1_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix7581 = some suffix7614 := by decide +kernel

private theorem ok_root_4_1_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix7614 = some suffix7635 := by decide +kernel

private theorem ok_root_4_1_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix7635 = some suffix7668 := by decide +kernel

private theorem ok_root_4_1_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix7668 = some suffix7693 := by decide +kernel

private theorem ok_root_4_1_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix7693 = some suffix7694 := by decide +kernel

private theorem ok_root_4_1_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix7694 = some suffix7695 := by decide +kernel

private theorem ok_root_4_1_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix7695 = some suffix7696 := by decide +kernel

private theorem ok_root_4_1_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix7696 = some suffix7697 := by decide +kernel

private theorem ok_root_4_1_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix7697 = some suffix7698 := by decide +kernel

private theorem ok_root_4_1_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix7698 = some suffix7699 := by decide +kernel

private theorem ok_root_4_1_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.l.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix7699 = some suffix7724 := by decide +kernel

private theorem ok_root_4_1_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.l.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix7724 = some suffix7743 := by decide +kernel

private theorem ok_root_4_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_5.l suffix7468 = some suffix7743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_3.r T3_4.l T4_1.r T5_5.l suffix7469 = some suffix7743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
            · exact ok_root_4_1_5_b10_b0
            · exact ok_root_4_1_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
            · exact ok_root_4_1_5_b10_b2
            · exact ok_root_4_1_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7474)
            · exact ok_root_4_1_5_b10_b4
            · exact ok_root_4_1_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7476)
            · exact ok_root_4_1_5_b10_b6
            · exact ok_root_4_1_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_4_1_5_b10_b8
            · exact ok_root_4_1_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_4_1_5_b10_b10
            · exact ok_root_4_1_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_4_1_5_b10_b12
            · exact ok_root_4_1_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7479)
            · exact ok_root_4_1_5_b10_b14
            · exact ok_root_4_1_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7693)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
            · exact ok_root_4_1_5_b10_b16
            · exact ok_root_4_1_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
            · exact ok_root_4_1_5_b10_b18
            · exact ok_root_4_1_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7614)
            · exact ok_root_4_1_5_b10_b20
            · exact ok_root_4_1_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7668)
            · exact ok_root_4_1_5_b10_b22
            · exact ok_root_4_1_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7694)
            · exact ok_root_4_1_5_b10_b24
            · exact ok_root_4_1_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7696)
            · exact ok_root_4_1_5_b10_b26
            · exact ok_root_4_1_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7698)
            · exact ok_root_4_1_5_b10_b28
            · exact ok_root_4_1_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_4_1_5_b10_b30
            · exact ok_root_4_1_5_b10_b31

private theorem ok_root_4_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_1.r T5_5.r suffix7743 = some suffix7750 := by decide +kernel

private theorem ok_root_4_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_5.l suffix7750 = some suffix7759 := by decide +kernel

private theorem ok_root_4_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_1.l T5_5.r suffix7759 = some suffix7759 := by decide +kernel

private theorem ok_root_4_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_5.l suffix7759 = some suffix7879 := by decide +kernel

private theorem ok_root_4_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_1.r T5_5.r suffix7879 = some suffix7882 := by decide +kernel

private theorem ok_root_4_1_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_5.l.l suffix7883 = some suffix7884 := by decide +kernel

private theorem ok_root_4_1_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.l T5_5.l.r suffix7884 = some suffix7885 := by decide +kernel

private theorem ok_root_4_1_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_5.l.l suffix7885 = some suffix7886 := by decide +kernel

private theorem ok_root_4_1_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.l.r T5_5.l.r suffix7886 = some suffix7887 := by decide +kernel

private theorem ok_root_4_1_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_5.l.l suffix7887 = some suffix7902 := by decide +kernel

private theorem ok_root_4_1_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.l T5_5.l.r suffix7902 = some suffix7903 := by decide +kernel

private theorem ok_root_4_1_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_5.l.l suffix7903 = some suffix7936 := by decide +kernel

private theorem ok_root_4_1_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.l.r T5_5.l.r suffix7936 = some suffix7937 := by decide +kernel

private theorem ok_root_4_1_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_5.l.l suffix7937 = some suffix7950 := by decide +kernel

private theorem ok_root_4_1_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.l T5_5.l.r suffix7950 = some suffix7951 := by decide +kernel

private theorem ok_root_4_1_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_5.l.l suffix7951 = some suffix7984 := by decide +kernel

private theorem ok_root_4_1_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.l.r T5_5.l.r suffix7984 = some suffix7985 := by decide +kernel

private theorem ok_root_4_1_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_5.l.l suffix7985 = some suffix8006 := by decide +kernel

private theorem ok_root_4_1_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.l T5_5.l.r suffix8006 = some suffix8007 := by decide +kernel

private theorem ok_root_4_1_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_5.l.l suffix8007 = some suffix8040 := by decide +kernel

private theorem ok_root_4_1_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.l.r T5_5.l.r suffix8040 = some suffix8063 := by decide +kernel

private theorem ok_root_4_1_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_5.l.l suffix8063 = some suffix8064 := by decide +kernel

private theorem ok_root_4_1_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.l T5_5.l.r suffix8064 = some suffix8064 := by decide +kernel

private theorem ok_root_4_1_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_5.l.l suffix8064 = some suffix8065 := by decide +kernel

private theorem ok_root_4_1_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.l.r T5_5.l.r suffix8065 = some suffix8066 := by decide +kernel

private theorem ok_root_4_1_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_5.l.l suffix8066 = some suffix8073 := by decide +kernel

private theorem ok_root_4_1_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.l T5_5.l.r suffix8073 = some suffix8074 := by decide +kernel

private theorem ok_root_4_1_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_5.l.l suffix8074 = some suffix8101 := by decide +kernel

private theorem ok_root_4_1_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.l.r T5_5.l.r suffix8101 = some suffix8102 := by decide +kernel

private theorem ok_root_4_1_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_5.l.l suffix8102 = some suffix8112 := by decide +kernel

private theorem ok_root_4_1_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.l T5_5.l.r suffix8112 = some suffix8113 := by decide +kernel

private theorem ok_root_4_1_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_5.l.l suffix8113 = some suffix8145 := by decide +kernel

private theorem ok_root_4_1_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.l.r T5_5.l.r suffix8145 = some suffix8146 := by decide +kernel

private theorem ok_root_4_1_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_5.l.l suffix8146 = some suffix8170 := by decide +kernel

private theorem ok_root_4_1_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.l T5_5.l.r suffix8170 = some suffix8171 := by decide +kernel

private theorem ok_root_4_1_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_5.l.l suffix8171 = some suffix8204 := by decide +kernel

private theorem ok_root_4_1_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.l.r T5_5.l.r suffix8204 = some suffix8233 := by decide +kernel

private theorem ok_root_4_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_5.l suffix7882 = some suffix8233 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.l T4_1.l T5_5.l suffix7883 = some suffix8233
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7884)
            · exact ok_root_4_1_5_b16_b0
            · exact ok_root_4_1_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
            · exact ok_root_4_1_5_b16_b2
            · exact ok_root_4_1_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7902)
            · exact ok_root_4_1_5_b16_b4
            · exact ok_root_4_1_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_4_1_5_b16_b6
            · exact ok_root_4_1_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
            · exact ok_root_4_1_5_b16_b8
            · exact ok_root_4_1_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
            · exact ok_root_4_1_5_b16_b10
            · exact ok_root_4_1_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8006)
            · exact ok_root_4_1_5_b16_b12
            · exact ok_root_4_1_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8040)
            · exact ok_root_4_1_5_b16_b14
            · exact ok_root_4_1_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
            · exact ok_root_4_1_5_b16_b16
            · exact ok_root_4_1_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8065)
            · exact ok_root_4_1_5_b16_b18
            · exact ok_root_4_1_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
            · exact ok_root_4_1_5_b16_b20
            · exact ok_root_4_1_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_4_1_5_b16_b22
            · exact ok_root_4_1_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8112)
            · exact ok_root_4_1_5_b16_b24
            · exact ok_root_4_1_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
            · exact ok_root_4_1_5_b16_b26
            · exact ok_root_4_1_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
            · exact ok_root_4_1_5_b16_b28
            · exact ok_root_4_1_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
            · exact ok_root_4_1_5_b16_b30
            · exact ok_root_4_1_5_b16_b31

private theorem ok_root_4_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_1.l T5_5.r suffix8233 = some suffix8238 := by decide +kernel

private theorem ok_root_4_1_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.l suffix8239 = some suffix8240 := by decide +kernel

private theorem ok_root_4_1_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.r suffix8240 = some suffix8241 := by decide +kernel

private theorem ok_root_4_1_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.l suffix8241 = some suffix8242 := by decide +kernel

private theorem ok_root_4_1_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.r suffix8242 = some suffix8243 := by decide +kernel

private theorem ok_root_4_1_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.l suffix8243 = some suffix8276 := by decide +kernel

private theorem ok_root_4_1_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.r suffix8276 = some suffix8277 := by decide +kernel

private theorem ok_root_4_1_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.l suffix8277 = some suffix8310 := by decide +kernel

private theorem ok_root_4_1_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.r suffix8310 = some suffix8311 := by decide +kernel

private theorem ok_root_4_1_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.l suffix8311 = some suffix8344 := by decide +kernel

private theorem ok_root_4_1_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.r suffix8344 = some suffix8374 := by decide +kernel

private theorem ok_root_4_1_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.l suffix8374 = some suffix8407 := by decide +kernel

private theorem ok_root_4_1_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.r suffix8407 = some suffix8435 := by decide +kernel

private theorem ok_root_4_1_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.l suffix8435 = some suffix8468 := by decide +kernel

private theorem ok_root_4_1_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.r suffix8468 = some suffix8501 := by decide +kernel

private theorem ok_root_4_1_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.l suffix8501 = some suffix8534 := by decide +kernel

private theorem ok_root_4_1_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.r suffix8534 = some suffix8567 := by decide +kernel

private theorem ok_root_4_1_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.l suffix8567 = some suffix8568 := by decide +kernel

private theorem ok_root_4_1_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.l T5_5.l.r suffix8568 = some suffix8569 := by decide +kernel

private theorem ok_root_4_1_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.l suffix8569 = some suffix8570 := by decide +kernel

private theorem ok_root_4_1_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.l T4_1.r.r T5_5.l.r suffix8570 = some suffix8571 := by decide +kernel

private theorem ok_root_4_1_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.l suffix8571 = some suffix8604 := by decide +kernel

private theorem ok_root_4_1_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.l T5_5.l.r suffix8604 = some suffix8605 := by decide +kernel

private theorem ok_root_4_1_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.l suffix8605 = some suffix8637 := by decide +kernel

private theorem ok_root_4_1_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.l.r T4_1.r.r T5_5.l.r suffix8637 = some suffix8638 := by decide +kernel

private theorem ok_root_4_1_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.l suffix8638 = some suffix8671 := by decide +kernel

private theorem ok_root_4_1_5_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.l T5_5.l.r suffix8671 = some suffix8672 := by decide +kernel

private theorem ok_root_4_1_5_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.l suffix8672 = some suffix8705 := by decide +kernel

private theorem ok_root_4_1_5_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.l T4_1.r.r T5_5.l.r suffix8705 = some suffix8706 := by decide +kernel

private theorem ok_root_4_1_5_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.l suffix8706 = some suffix8739 := by decide +kernel

private theorem ok_root_4_1_5_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.l T5_5.l.r suffix8739 = some suffix8772 := by decide +kernel

private theorem ok_root_4_1_5_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.l suffix8772 = some suffix8805 := by decide +kernel

private theorem ok_root_4_1_5_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.l.r T4_1.r.r T5_5.l.r suffix8805 = some suffix8838 := by decide +kernel

private theorem ok_root_4_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_5.l suffix8238 = some suffix8838 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.l T4_1.r T5_5.l suffix8239 = some suffix8838
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8567)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8240)
            · exact ok_root_4_1_5_b18_b0
            · exact ok_root_4_1_5_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
            · exact ok_root_4_1_5_b18_b2
            · exact ok_root_4_1_5_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8276)
            · exact ok_root_4_1_5_b18_b4
            · exact ok_root_4_1_5_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
            · exact ok_root_4_1_5_b18_b6
            · exact ok_root_4_1_5_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
            · exact ok_root_4_1_5_b18_b8
            · exact ok_root_4_1_5_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8407)
            · exact ok_root_4_1_5_b18_b10
            · exact ok_root_4_1_5_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8468)
            · exact ok_root_4_1_5_b18_b12
            · exact ok_root_4_1_5_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8534)
            · exact ok_root_4_1_5_b18_b14
            · exact ok_root_4_1_5_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8568)
            · exact ok_root_4_1_5_b18_b16
            · exact ok_root_4_1_5_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8570)
            · exact ok_root_4_1_5_b18_b18
            · exact ok_root_4_1_5_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8604)
            · exact ok_root_4_1_5_b18_b20
            · exact ok_root_4_1_5_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8637)
            · exact ok_root_4_1_5_b18_b22
            · exact ok_root_4_1_5_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8671)
            · exact ok_root_4_1_5_b18_b24
            · exact ok_root_4_1_5_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8705)
            · exact ok_root_4_1_5_b18_b26
            · exact ok_root_4_1_5_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
            · exact ok_root_4_1_5_b18_b28
            · exact ok_root_4_1_5_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8805)
            · exact ok_root_4_1_5_b18_b30
            · exact ok_root_4_1_5_b18_b31

private theorem ok_root_4_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_1.r T5_5.r suffix8838 = some suffix8847 := by decide +kernel

private theorem ok_root_4_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_1.l T5_5.l suffix8847 = some suffix8996 := by decide +kernel

private theorem ok_root_4_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_1.l T5_5.r suffix8996 = some suffix8997 := by decide +kernel

private theorem ok_root_4_1_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.l T5_5.l.l suffix8998 = some suffix9029 := by decide +kernel

private theorem ok_root_4_1_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.l T5_5.l.r suffix9029 = some suffix9030 := by decide +kernel

private theorem ok_root_4_1_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.r T5_5.l.l suffix9030 = some suffix9060 := by decide +kernel

private theorem ok_root_4_1_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.r.l T4_1.r.r T5_5.l.r suffix9060 = some suffix9061 := by decide +kernel

private theorem ok_root_4_1_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.l T5_5.l.l suffix9061 = some suffix9062 := by decide +kernel

private theorem ok_root_4_1_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.l T5_5.l.r suffix9062 = some suffix9062 := by decide +kernel

private theorem ok_root_4_1_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.r T5_5.l.l suffix9062 = some suffix9063 := by decide +kernel

private theorem ok_root_4_1_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.l T3_4.r.r T4_1.r.r T5_5.l.r suffix9063 = some suffix9063 := by decide +kernel

private theorem ok_root_4_1_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.l T5_5.l.l suffix9063 = some suffix9096 := by decide +kernel

private theorem ok_root_4_1_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.l T5_5.l.r suffix9096 = some suffix9124 := by decide +kernel

private theorem ok_root_4_1_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.r T5_5.l.l suffix9124 = some suffix9157 := by decide +kernel

private theorem ok_root_4_1_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.r.l T4_1.r.r T5_5.l.r suffix9157 = some suffix9188 := by decide +kernel

private theorem ok_root_4_1_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.l T5_5.l.l suffix9188 = some suffix9189 := by decide +kernel

private theorem ok_root_4_1_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.l T5_5.l.r suffix9189 = some suffix9190 := by decide +kernel

private theorem ok_root_4_1_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.r T5_5.l.l suffix9190 = some suffix9191 := by decide +kernel

private theorem ok_root_4_1_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.l.r T3_4.r.r T4_1.r.r T5_5.l.r suffix9191 = some suffix9192 := by decide +kernel

private theorem ok_root_4_1_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.l T5_5.l.l suffix9192 = some suffix9225 := by decide +kernel

private theorem ok_root_4_1_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.l T5_5.l.r suffix9225 = some suffix9226 := by decide +kernel

private theorem ok_root_4_1_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.r T5_5.l.l suffix9226 = some suffix9257 := by decide +kernel

private theorem ok_root_4_1_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.r.l T4_1.r.r T5_5.l.r suffix9257 = some suffix9258 := by decide +kernel

private theorem ok_root_4_1_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.l T5_5.l.l suffix9258 = some suffix9259 := by decide +kernel

private theorem ok_root_4_1_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.l T5_5.l.r suffix9259 = some suffix9260 := by decide +kernel

private theorem ok_root_4_1_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.r T5_5.l.l suffix9260 = some suffix9261 := by decide +kernel

private theorem ok_root_4_1_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.l T3_4.r.r T4_1.r.r T5_5.l.r suffix9261 = some suffix9262 := by decide +kernel

private theorem ok_root_4_1_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.l T5_5.l.l suffix9262 = some suffix9295 := by decide +kernel

private theorem ok_root_4_1_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.l T5_5.l.r suffix9295 = some suffix9328 := by decide +kernel

private theorem ok_root_4_1_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.r T5_5.l.l suffix9328 = some suffix9361 := by decide +kernel

private theorem ok_root_4_1_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.r.l T4_1.r.r T5_5.l.r suffix9361 = some suffix9394 := by decide +kernel

private theorem ok_root_4_1_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.l T5_5.l.l suffix9394 = some suffix9395 := by decide +kernel

private theorem ok_root_4_1_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.l T5_5.l.r suffix9395 = some suffix9396 := by decide +kernel

private theorem ok_root_4_1_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.r T5_5.l.l suffix9396 = some suffix9397 := by decide +kernel

private theorem ok_root_4_1_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.l.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.l.r T3_4.r.r T4_1.r.r T5_5.l.r suffix9397 = some suffix9398 := by decide +kernel

private theorem ok_root_4_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_1.r T5_5.l suffix8997 = some suffix9398 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.l T3_4.r T4_1.r T5_5.l suffix8998 = some suffix9398
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9063)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9029)
            · exact ok_root_4_1_5_b22_b0
            · exact ok_root_4_1_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9060)
            · exact ok_root_4_1_5_b22_b2
            · exact ok_root_4_1_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9062)
            · exact ok_root_4_1_5_b22_b4
            · exact ok_root_4_1_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9063)
            · exact ok_root_4_1_5_b22_b6
            · exact ok_root_4_1_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9096)
            · exact ok_root_4_1_5_b22_b8
            · exact ok_root_4_1_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_4_1_5_b22_b10
            · exact ok_root_4_1_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
            · exact ok_root_4_1_5_b22_b12
            · exact ok_root_4_1_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
            · exact ok_root_4_1_5_b22_b14
            · exact ok_root_4_1_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
            · exact ok_root_4_1_5_b22_b16
            · exact ok_root_4_1_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
            · exact ok_root_4_1_5_b22_b18
            · exact ok_root_4_1_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
            · exact ok_root_4_1_5_b22_b20
            · exact ok_root_4_1_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
            · exact ok_root_4_1_5_b22_b22
            · exact ok_root_4_1_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
            · exact ok_root_4_1_5_b22_b24
            · exact ok_root_4_1_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9361)
            · exact ok_root_4_1_5_b22_b26
            · exact ok_root_4_1_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9395)
            · exact ok_root_4_1_5_b22_b28
            · exact ok_root_4_1_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9397)
            · exact ok_root_4_1_5_b22_b30
            · exact ok_root_4_1_5_b22_b31

private theorem ok_root_4_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_1.r T5_5.r suffix9398 = some suffix9405 := by decide +kernel

private theorem ok_root_4_1_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.l.l T5_5.l.l suffix9406 = some suffix9407 := by decide +kernel

private theorem ok_root_4_1_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.l.l T5_5.l.r suffix9407 = some suffix9407 := by decide +kernel

private theorem ok_root_4_1_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.l.r T5_5.l.l suffix9407 = some suffix9427 := by decide +kernel

private theorem ok_root_4_1_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.l.r T5_5.l.r suffix9427 = some suffix9435 := by decide +kernel

private theorem ok_root_4_1_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.l.l T5_5.l.l suffix9435 = some suffix9442 := by decide +kernel

private theorem ok_root_4_1_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.l.l T5_5.l.r suffix9442 = some suffix9443 := by decide +kernel

private theorem ok_root_4_1_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.l.r T5_5.l.l suffix9443 = some suffix9476 := by decide +kernel

private theorem ok_root_4_1_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.l.r T5_5.l.r suffix9476 = some suffix9497 := by decide +kernel

private theorem ok_root_4_1_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.l.l T5_5.l.l suffix9497 = some suffix9497 := by decide +kernel

private theorem ok_root_4_1_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.l.l T5_5.l.r suffix9497 = some suffix9497 := by decide +kernel

private theorem ok_root_4_1_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.l.r T5_5.l.l suffix9497 = some suffix9499 := by decide +kernel

private theorem ok_root_4_1_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.l.r T5_5.l.r suffix9499 = some suffix9500 := by decide +kernel

private theorem ok_root_4_1_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.l.l T5_5.l.l suffix9500 = some suffix9500 := by decide +kernel

private theorem ok_root_4_1_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.l.l T5_5.l.r suffix9500 = some suffix9500 := by decide +kernel

private theorem ok_root_4_1_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.l.r T5_5.l.l suffix9500 = some suffix9509 := by decide +kernel

private theorem ok_root_4_1_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.l.r T5_5.l.r suffix9509 = some suffix9512 := by decide +kernel

private theorem ok_root_4_1_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.l.l T5_5.l.l suffix9512 = some suffix9515 := by decide +kernel

private theorem ok_root_4_1_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.l.l T5_5.l.r suffix9515 = some suffix9516 := by decide +kernel

private theorem ok_root_4_1_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.l.r T5_5.l.l suffix9516 = some suffix9544 := by decide +kernel

private theorem ok_root_4_1_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.l.r T5_5.l.r suffix9544 = some suffix9558 := by decide +kernel

private theorem ok_root_4_1_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.l.l T5_5.l.l suffix9558 = some suffix9569 := by decide +kernel

private theorem ok_root_4_1_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.l.l T5_5.l.r suffix9569 = some suffix9570 := by decide +kernel

private theorem ok_root_4_1_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.l.r T5_5.l.l suffix9570 = some suffix9603 := by decide +kernel

private theorem ok_root_4_1_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.l.r T5_5.l.r suffix9603 = some suffix9633 := by decide +kernel

private theorem ok_root_4_1_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.l.l T5_5.l.l suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_4_1_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.l.l T5_5.l.r suffix9633 = some suffix9633 := by decide +kernel

private theorem ok_root_4_1_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.l.r T5_5.l.l suffix9633 = some suffix9634 := by decide +kernel

private theorem ok_root_4_1_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.l.r T5_5.l.r suffix9634 = some suffix9635 := by decide +kernel

private theorem ok_root_4_1_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.l.l T5_5.l.l suffix9635 = some suffix9636 := by decide +kernel

private theorem ok_root_4_1_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.l.l T5_5.l.r suffix9636 = some suffix9636 := by decide +kernel

private theorem ok_root_4_1_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.l.r T5_5.l.l suffix9636 = some suffix9652 := by decide +kernel

private theorem ok_root_4_1_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.l.r T5_5.l.r suffix9652 = some suffix9663 := by decide +kernel

private theorem ok_root_4_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_1.l T5_5.l suffix9405 = some suffix9663 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.l T4_1.l T5_5.l suffix9406 = some suffix9663
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9512)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9407)
            · exact ok_root_4_1_5_b24_b0
            · exact ok_root_4_1_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9427)
            · exact ok_root_4_1_5_b24_b2
            · exact ok_root_4_1_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9442)
            · exact ok_root_4_1_5_b24_b4
            · exact ok_root_4_1_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
            · exact ok_root_4_1_5_b24_b6
            · exact ok_root_4_1_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
            · exact ok_root_4_1_5_b24_b8
            · exact ok_root_4_1_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
            · exact ok_root_4_1_5_b24_b10
            · exact ok_root_4_1_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
            · exact ok_root_4_1_5_b24_b12
            · exact ok_root_4_1_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_4_1_5_b24_b14
            · exact ok_root_4_1_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9515)
            · exact ok_root_4_1_5_b24_b16
            · exact ok_root_4_1_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
            · exact ok_root_4_1_5_b24_b18
            · exact ok_root_4_1_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9569)
            · exact ok_root_4_1_5_b24_b20
            · exact ok_root_4_1_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9603)
            · exact ok_root_4_1_5_b24_b22
            · exact ok_root_4_1_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
            · exact ok_root_4_1_5_b24_b24
            · exact ok_root_4_1_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9634)
            · exact ok_root_4_1_5_b24_b26
            · exact ok_root_4_1_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9636)
            · exact ok_root_4_1_5_b24_b28
            · exact ok_root_4_1_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_4_1_5_b24_b30
            · exact ok_root_4_1_5_b24_b31

private theorem ok_root_4_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_1.l T5_5.r suffix9663 = some suffix9676 := by decide +kernel

private theorem ok_root_4_1_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix9677 = some suffix9710 := by decide +kernel

private theorem ok_root_4_1_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix9710 = some suffix9740 := by decide +kernel

private theorem ok_root_4_1_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix9740 = some suffix9773 := by decide +kernel

private theorem ok_root_4_1_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix9773 = some suffix9806 := by decide +kernel

private theorem ok_root_4_1_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix9806 = some suffix9839 := by decide +kernel

private theorem ok_root_4_1_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix9839 = some suffix9872 := by decide +kernel

private theorem ok_root_4_1_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix9872 = some suffix9905 := by decide +kernel

private theorem ok_root_4_1_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix9905 = some suffix9938 := by decide +kernel

private theorem ok_root_4_1_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix9938 = some suffix9955 := by decide +kernel

private theorem ok_root_4_1_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix9955 = some suffix9963 := by decide +kernel

private theorem ok_root_4_1_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix9963 = some suffix9989 := by decide +kernel

private theorem ok_root_4_1_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix9989 = some suffix10016 := by decide +kernel

private theorem ok_root_4_1_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix10016 = some suffix10045 := by decide +kernel

private theorem ok_root_4_1_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix10045 = some suffix10071 := by decide +kernel

private theorem ok_root_4_1_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix10071 = some suffix10104 := by decide +kernel

private theorem ok_root_4_1_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix10104 = some suffix10137 := by decide +kernel

private theorem ok_root_4_1_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix10137 = some suffix10170 := by decide +kernel

private theorem ok_root_4_1_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix10170 = some suffix10203 := by decide +kernel

private theorem ok_root_4_1_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix10203 = some suffix10236 := by decide +kernel

private theorem ok_root_4_1_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix10236 = some suffix10269 := by decide +kernel

private theorem ok_root_4_1_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix10269 = some suffix10302 := by decide +kernel

private theorem ok_root_4_1_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix10302 = some suffix10335 := by decide +kernel

private theorem ok_root_4_1_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix10335 = some suffix10368 := by decide +kernel

private theorem ok_root_4_1_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix10368 = some suffix10401 := by decide +kernel

private theorem ok_root_4_1_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix10401 = some suffix10402 := by decide +kernel

private theorem ok_root_4_1_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix10402 = some suffix10421 := by decide +kernel

private theorem ok_root_4_1_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix10421 = some suffix10422 := by decide +kernel

private theorem ok_root_4_1_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix10422 = some suffix10450 := by decide +kernel

private theorem ok_root_4_1_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix10450 = some suffix10483 := by decide +kernel

private theorem ok_root_4_1_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix10483 = some suffix10516 := by decide +kernel

private theorem ok_root_4_1_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix10516 = some suffix10549 := by decide +kernel

private theorem ok_root_4_1_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix10549 = some suffix10582 := by decide +kernel

private theorem ok_root_4_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_1.r T5_5.l suffix9676 = some suffix10582 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.l T4_1.r T5_5.l suffix9677 = some suffix10582
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9710)
            · exact ok_root_4_1_5_b26_b0
            · exact ok_root_4_1_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9773)
            · exact ok_root_4_1_5_b26_b2
            · exact ok_root_4_1_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
            · exact ok_root_4_1_5_b26_b4
            · exact ok_root_4_1_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
            · exact ok_root_4_1_5_b26_b6
            · exact ok_root_4_1_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_4_1_5_b26_b8
            · exact ok_root_4_1_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9989)
            · exact ok_root_4_1_5_b26_b10
            · exact ok_root_4_1_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10045)
            · exact ok_root_4_1_5_b26_b12
            · exact ok_root_4_1_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10104)
            · exact ok_root_4_1_5_b26_b14
            · exact ok_root_4_1_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10170)
            · exact ok_root_4_1_5_b26_b16
            · exact ok_root_4_1_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10236)
            · exact ok_root_4_1_5_b26_b18
            · exact ok_root_4_1_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10302)
            · exact ok_root_4_1_5_b26_b20
            · exact ok_root_4_1_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10368)
            · exact ok_root_4_1_5_b26_b22
            · exact ok_root_4_1_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10402)
            · exact ok_root_4_1_5_b26_b24
            · exact ok_root_4_1_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10422)
            · exact ok_root_4_1_5_b26_b26
            · exact ok_root_4_1_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10483)
            · exact ok_root_4_1_5_b26_b28
            · exact ok_root_4_1_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_4_1_5_b26_b30
            · exact ok_root_4_1_5_b26_b31

private theorem ok_root_4_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_1.r T5_5.r suffix10582 = some suffix10815 := by decide +kernel

private theorem ok_root_4_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_1.l T5_5.l suffix10815 = some suffix10954 := by decide +kernel

private theorem ok_root_4_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_1.l T5_5.r suffix10954 = some suffix10957 := by decide +kernel

private theorem ok_root_4_1_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.l suffix10958 = some suffix10991 := by decide +kernel

private theorem ok_root_4_1_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.r suffix10991 = some suffix11021 := by decide +kernel

private theorem ok_root_4_1_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.l suffix11021 = some suffix11054 := by decide +kernel

private theorem ok_root_4_1_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.r suffix11054 = some suffix11087 := by decide +kernel

private theorem ok_root_4_1_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.l suffix11087 = some suffix11088 := by decide +kernel

private theorem ok_root_4_1_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.r suffix11088 = some suffix11089 := by decide +kernel

private theorem ok_root_4_1_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.l suffix11089 = some suffix11090 := by decide +kernel

private theorem ok_root_4_1_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.r suffix11090 = some suffix11091 := by decide +kernel

private theorem ok_root_4_1_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.l suffix11091 = some suffix11117 := by decide +kernel

private theorem ok_root_4_1_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.r suffix11117 = some suffix11134 := by decide +kernel

private theorem ok_root_4_1_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.l suffix11134 = some suffix11167 := by decide +kernel

private theorem ok_root_4_1_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.r suffix11167 = some suffix11197 := by decide +kernel

private theorem ok_root_4_1_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.l suffix11197 = some suffix11198 := by decide +kernel

private theorem ok_root_4_1_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.r suffix11198 = some suffix11199 := by decide +kernel

private theorem ok_root_4_1_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.l suffix11199 = some suffix11200 := by decide +kernel

private theorem ok_root_4_1_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.r suffix11200 = some suffix11201 := by decide +kernel

private theorem ok_root_4_1_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.l suffix11201 = some suffix11234 := by decide +kernel

private theorem ok_root_4_1_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.r suffix11234 = some suffix11267 := by decide +kernel

private theorem ok_root_4_1_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.l suffix11267 = some suffix11300 := by decide +kernel

private theorem ok_root_4_1_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.r suffix11300 = some suffix11333 := by decide +kernel

private theorem ok_root_4_1_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.l suffix11333 = some suffix11334 := by decide +kernel

private theorem ok_root_4_1_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.r suffix11334 = some suffix11335 := by decide +kernel

private theorem ok_root_4_1_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.l suffix11335 = some suffix11336 := by decide +kernel

private theorem ok_root_4_1_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.r suffix11336 = some suffix11337 := by decide +kernel

private theorem ok_root_4_1_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.l suffix11337 = some suffix11370 := by decide +kernel

private theorem ok_root_4_1_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.r suffix11370 = some suffix11402 := by decide +kernel

private theorem ok_root_4_1_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.l suffix11402 = some suffix11435 := by decide +kernel

private theorem ok_root_4_1_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.r suffix11435 = some suffix11468 := by decide +kernel

private theorem ok_root_4_1_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.l suffix11468 = some suffix11469 := by decide +kernel

private theorem ok_root_4_1_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.r suffix11469 = some suffix11470 := by decide +kernel

private theorem ok_root_4_1_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.l suffix11470 = some suffix11471 := by decide +kernel

private theorem ok_root_4_1_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.r suffix11471 = some suffix11472 := by decide +kernel

private theorem ok_root_4_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_5.l suffix10957 = some suffix11472 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.r T4_1.r T5_5.l suffix10958 = some suffix11472
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11201)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10991)
            · exact ok_root_4_1_5_b30_b0
            · exact ok_root_4_1_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
            · exact ok_root_4_1_5_b30_b2
            · exact ok_root_4_1_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
            · exact ok_root_4_1_5_b30_b4
            · exact ok_root_4_1_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11090)
            · exact ok_root_4_1_5_b30_b6
            · exact ok_root_4_1_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11197)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11117)
            · exact ok_root_4_1_5_b30_b8
            · exact ok_root_4_1_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
            · exact ok_root_4_1_5_b30_b10
            · exact ok_root_4_1_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
            · exact ok_root_4_1_5_b30_b12
            · exact ok_root_4_1_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11200)
            · exact ok_root_4_1_5_b30_b14
            · exact ok_root_4_1_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11234)
            · exact ok_root_4_1_5_b30_b16
            · exact ok_root_4_1_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
            · exact ok_root_4_1_5_b30_b18
            · exact ok_root_4_1_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11334)
            · exact ok_root_4_1_5_b30_b20
            · exact ok_root_4_1_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11336)
            · exact ok_root_4_1_5_b30_b22
            · exact ok_root_4_1_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11370)
            · exact ok_root_4_1_5_b30_b24
            · exact ok_root_4_1_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11435)
            · exact ok_root_4_1_5_b30_b26
            · exact ok_root_4_1_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11469)
            · exact ok_root_4_1_5_b30_b28
            · exact ok_root_4_1_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
            · exact ok_root_4_1_5_b30_b30
            · exact ok_root_4_1_5_b30_b31

private theorem ok_root_4_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_1.r T5_5.r suffix11472 = some suffix11604 := by decide +kernel

private theorem ok_root_4_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_5.v) T1_10 T2_3 T3_4 T4_1 T5_5 suffix6911 = some suffix11604 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_1 T5_5 suffix6912 = some suffix11604
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7015)
            · exact ok_root_4_1_5_b0
            · exact ok_root_4_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7301)
            · exact ok_root_4_1_5_b2
            · exact ok_root_4_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
            · exact ok_root_4_1_5_b4
            · exact ok_root_4_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_4_1_5_b6
            · exact ok_root_4_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7467)
            · exact ok_root_4_1_5_b8
            · exact ok_root_4_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
            · exact ok_root_4_1_5_b10
            · exact ok_root_4_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_4_1_5_b12
            · exact ok_root_4_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
            · exact ok_root_4_1_5_b14
            · exact ok_root_4_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
            · exact ok_root_4_1_5_b16
            · exact ok_root_4_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8838)
            · exact ok_root_4_1_5_b18
            · exact ok_root_4_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
            · exact ok_root_4_1_5_b20
            · exact ok_root_4_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9398)
            · exact ok_root_4_1_5_b22
            · exact ok_root_4_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_4_1_5_b24
            · exact ok_root_4_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10582)
            · exact ok_root_4_1_5_b26
            · exact ok_root_4_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10954)
            · exact ok_root_4_1_5_b28
            · exact ok_root_4_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
            · exact ok_root_4_1_5_b30
            · exact ok_root_4_1_5_b31

private theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix11604 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1_10 : run_root_4_1 T5_10 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix772 = some suffix11607 := by
  have h12 : allH [] run_root_4_1 suffix11607 = some suffix11607 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

private noncomputable def run_root_4_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add v.v) T1_10 T2_3 T3_4 T4_2 v

private theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix11607 = some suffix11607 := by decide +kernel

private theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix11607 = some suffix11608 := by decide +kernel

private theorem ok_root_4_2_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.l suffix11609 = some suffix11616 := by decide +kernel

private theorem ok_root_4_2_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_4.r suffix11616 = some suffix11795 := by decide +kernel

private theorem ok_root_4_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.l suffix11795 = some suffix11795 := by decide +kernel

private theorem ok_root_4_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_4.r suffix11795 = some suffix11796 := by decide +kernel

private theorem ok_root_4_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.l suffix11796 = some suffix11800 := by decide +kernel

private theorem ok_root_4_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_4.r suffix11800 = some suffix11897 := by decide +kernel

private theorem ok_root_4_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.l suffix11897 = some suffix11897 := by decide +kernel

private theorem ok_root_4_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_4.r suffix11897 = some suffix11898 := by decide +kernel

private theorem ok_root_4_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.l suffix11898 = some suffix11899 := by decide +kernel

private theorem ok_root_4_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_4.r suffix11899 = some suffix11980 := by decide +kernel

private theorem ok_root_4_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.l suffix11980 = some suffix11980 := by decide +kernel

private theorem ok_root_4_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_4.r suffix11980 = some suffix11981 := by decide +kernel

private theorem ok_root_4_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.l suffix11981 = some suffix11982 := by decide +kernel

private theorem ok_root_4_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_4.r suffix11982 = some suffix12024 := by decide +kernel

private theorem ok_root_4_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.l suffix12024 = some suffix12024 := by decide +kernel

private theorem ok_root_4_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_4.r suffix12024 = some suffix12025 := by decide +kernel

private theorem ok_root_4_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.l suffix12025 = some suffix12028 := by decide +kernel

private theorem ok_root_4_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_4.r suffix12028 = some suffix12233 := by decide +kernel

private theorem ok_root_4_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.l suffix12233 = some suffix12233 := by decide +kernel

private theorem ok_root_4_2_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_4.r suffix12233 = some suffix12234 := by decide +kernel

private theorem ok_root_4_2_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.l suffix12234 = some suffix12237 := by decide +kernel

private theorem ok_root_4_2_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_4.r suffix12237 = some suffix12378 := by decide +kernel

private theorem ok_root_4_2_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.l suffix12378 = some suffix12378 := by decide +kernel

private theorem ok_root_4_2_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_4.r suffix12378 = some suffix12379 := by decide +kernel

private theorem ok_root_4_2_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.l suffix12379 = some suffix12379 := by decide +kernel

private theorem ok_root_4_2_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_4.r suffix12379 = some suffix12468 := by decide +kernel

private theorem ok_root_4_2_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.l suffix12468 = some suffix12468 := by decide +kernel

private theorem ok_root_4_2_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_4.r suffix12468 = some suffix12469 := by decide +kernel

private theorem ok_root_4_2_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.l suffix12469 = some suffix12470 := by decide +kernel

private theorem ok_root_4_2_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_4.r suffix12470 = some suffix12568 := by decide +kernel

private theorem ok_root_4_2_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.l suffix12568 = some suffix12568 := by decide +kernel

private theorem ok_root_4_2_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_4.r suffix12568 = some suffix12570 := by decide +kernel

private theorem ok_root_4_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_4.v) T1_10 T2_3 T3_4 T4_2 T5_4 suffix11608 = some suffix12570 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_2 T5_4 suffix11609 = some suffix12570
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12025)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
            · exact ok_root_4_2_4_b0
            · exact ok_root_4_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11795)
            · exact ok_root_4_2_4_b2
            · exact ok_root_4_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_4_2_4_b4
            · exact ok_root_4_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11897)
            · exact ok_root_4_2_4_b6
            · exact ok_root_4_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11899)
            · exact ok_root_4_2_4_b8
            · exact ok_root_4_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11980)
            · exact ok_root_4_2_4_b10
            · exact ok_root_4_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11982)
            · exact ok_root_4_2_4_b12
            · exact ok_root_4_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12024)
            · exact ok_root_4_2_4_b14
            · exact ok_root_4_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12379)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12028)
            · exact ok_root_4_2_4_b16
            · exact ok_root_4_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12233)
            · exact ok_root_4_2_4_b18
            · exact ok_root_4_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
            · exact ok_root_4_2_4_b20
            · exact ok_root_4_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12378)
            · exact ok_root_4_2_4_b22
            · exact ok_root_4_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12379)
            · exact ok_root_4_2_4_b24
            · exact ok_root_4_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12468)
            · exact ok_root_4_2_4_b26
            · exact ok_root_4_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12470)
            · exact ok_root_4_2_4_b28
            · exact ok_root_4_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
            · exact ok_root_4_2_4_b30
            · exact ok_root_4_2_4_b31

private theorem ok_root_4_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.l suffix12571 = some suffix12639 := by decide +kernel

private theorem ok_root_4_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.l T5_5.r suffix12639 = some suffix12640 := by decide +kernel

private theorem ok_root_4_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.l suffix12640 = some suffix12641 := by decide +kernel

private theorem ok_root_4_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.l T4_2.r T5_5.r suffix12641 = some suffix12641 := by decide +kernel

private theorem ok_root_4_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.l suffix12641 = some suffix12675 := by decide +kernel

private theorem ok_root_4_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.l T5_5.r suffix12675 = some suffix12675 := by decide +kernel

private theorem ok_root_4_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.l suffix12675 = some suffix12676 := by decide +kernel

private theorem ok_root_4_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_4.r T4_2.r T5_5.r suffix12676 = some suffix12676 := by decide +kernel

private theorem ok_root_4_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.l suffix12676 = some suffix12803 := by decide +kernel

private theorem ok_root_4_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.l T5_5.r suffix12803 = some suffix12809 := by decide +kernel

private theorem ok_root_4_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.l suffix12809 = some suffix12810 := by decide +kernel

private theorem ok_root_4_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.l T4_2.r T5_5.r suffix12810 = some suffix12811 := by decide +kernel

private theorem ok_root_4_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.l suffix12811 = some suffix12907 := by decide +kernel

private theorem ok_root_4_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.l T5_5.r suffix12907 = some suffix12911 := by decide +kernel

private theorem ok_root_4_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.l suffix12911 = some suffix12912 := by decide +kernel

private theorem ok_root_4_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_4.r T4_2.r T5_5.r suffix12912 = some suffix12913 := by decide +kernel

private theorem ok_root_4_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.l suffix12913 = some suffix13126 := by decide +kernel

private theorem ok_root_4_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.l T5_5.r suffix13126 = some suffix13129 := by decide +kernel

private theorem ok_root_4_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.l suffix13129 = some suffix13130 := by decide +kernel

private theorem ok_root_4_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.l T4_2.r T5_5.r suffix13130 = some suffix13130 := by decide +kernel

private theorem ok_root_4_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.l suffix13130 = some suffix13314 := by decide +kernel

private theorem ok_root_4_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.l T5_5.r suffix13314 = some suffix13318 := by decide +kernel

private theorem ok_root_4_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.l suffix13318 = some suffix13319 := by decide +kernel

private theorem ok_root_4_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_4.r T4_2.r T5_5.r suffix13319 = some suffix13319 := by decide +kernel

private theorem ok_root_4_2_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l suffix13320 = some suffix13353 := by decide +kernel

private theorem ok_root_4_2_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r suffix13353 = some suffix13379 := by decide +kernel

private theorem ok_root_4_2_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l suffix13379 = some suffix13380 := by decide +kernel

private theorem ok_root_4_2_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r suffix13380 = some suffix13381 := by decide +kernel

private theorem ok_root_4_2_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l suffix13381 = some suffix13414 := by decide +kernel

private theorem ok_root_4_2_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r suffix13414 = some suffix13447 := by decide +kernel

private theorem ok_root_4_2_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l suffix13447 = some suffix13471 := by decide +kernel

private theorem ok_root_4_2_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r suffix13471 = some suffix13487 := by decide +kernel

private theorem ok_root_4_2_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l suffix13487 = some suffix13488 := by decide +kernel

private theorem ok_root_4_2_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r suffix13488 = some suffix13509 := by decide +kernel

private theorem ok_root_4_2_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l suffix13509 = some suffix13510 := by decide +kernel

private theorem ok_root_4_2_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r suffix13510 = some suffix13511 := by decide +kernel

private theorem ok_root_4_2_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l suffix13511 = some suffix13544 := by decide +kernel

private theorem ok_root_4_2_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r suffix13544 = some suffix13577 := by decide +kernel

private theorem ok_root_4_2_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l suffix13577 = some suffix13594 := by decide +kernel

private theorem ok_root_4_2_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r suffix13594 = some suffix13615 := by decide +kernel

private theorem ok_root_4_2_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.l suffix13615 = some suffix13641 := by decide +kernel

private theorem ok_root_4_2_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.l T5_5.l.r suffix13641 = some suffix13665 := by decide +kernel

private theorem ok_root_4_2_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.l suffix13665 = some suffix13666 := by decide +kernel

private theorem ok_root_4_2_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.l T4_2.l.r T5_5.l.r suffix13666 = some suffix13667 := by decide +kernel

private theorem ok_root_4_2_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.l suffix13667 = some suffix13700 := by decide +kernel

private theorem ok_root_4_2_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.l T5_5.l.r suffix13700 = some suffix13733 := by decide +kernel

private theorem ok_root_4_2_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.l suffix13733 = some suffix13754 := by decide +kernel

private theorem ok_root_4_2_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.l.r T4_2.l.r T5_5.l.r suffix13754 = some suffix13769 := by decide +kernel

private theorem ok_root_4_2_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.l suffix13769 = some suffix13770 := by decide +kernel

private theorem ok_root_4_2_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.l T5_5.l.r suffix13770 = some suffix13791 := by decide +kernel

private theorem ok_root_4_2_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.l suffix13791 = some suffix13792 := by decide +kernel

private theorem ok_root_4_2_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.l T4_2.l.r T5_5.l.r suffix13792 = some suffix13793 := by decide +kernel

private theorem ok_root_4_2_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.l suffix13793 = some suffix13824 := by decide +kernel

private theorem ok_root_4_2_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.l T5_5.l.r suffix13824 = some suffix13857 := by decide +kernel

private theorem ok_root_4_2_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.l suffix13857 = some suffix13871 := by decide +kernel

private theorem ok_root_4_2_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.l.r T4_2.l.r T5_5.l.r suffix13871 = some suffix13896 := by decide +kernel

private theorem ok_root_4_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.l suffix13319 = some suffix13896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.l suffix13320 = some suffix13896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13615)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13353)
            · exact ok_root_4_2_5_b24_b0
            · exact ok_root_4_2_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13380)
            · exact ok_root_4_2_5_b24_b2
            · exact ok_root_4_2_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13414)
            · exact ok_root_4_2_5_b24_b4
            · exact ok_root_4_2_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13471)
            · exact ok_root_4_2_5_b24_b6
            · exact ok_root_4_2_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13488)
            · exact ok_root_4_2_5_b24_b8
            · exact ok_root_4_2_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13510)
            · exact ok_root_4_2_5_b24_b10
            · exact ok_root_4_2_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13544)
            · exact ok_root_4_2_5_b24_b12
            · exact ok_root_4_2_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13594)
            · exact ok_root_4_2_5_b24_b14
            · exact ok_root_4_2_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
            · exact ok_root_4_2_5_b24_b16
            · exact ok_root_4_2_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13666)
            · exact ok_root_4_2_5_b24_b18
            · exact ok_root_4_2_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13700)
            · exact ok_root_4_2_5_b24_b20
            · exact ok_root_4_2_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13754)
            · exact ok_root_4_2_5_b24_b22
            · exact ok_root_4_2_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13770)
            · exact ok_root_4_2_5_b24_b24
            · exact ok_root_4_2_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13792)
            · exact ok_root_4_2_5_b24_b26
            · exact ok_root_4_2_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13824)
            · exact ok_root_4_2_5_b24_b28
            · exact ok_root_4_2_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13871)
            · exact ok_root_4_2_5_b24_b30
            · exact ok_root_4_2_5_b24_b31

private theorem ok_root_4_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.l T5_5.r suffix13896 = some suffix14015 := by decide +kernel

private theorem ok_root_4_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.l suffix14015 = some suffix14020 := by decide +kernel

private theorem ok_root_4_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.l T4_2.r T5_5.r suffix14020 = some suffix14022 := by decide +kernel

private theorem ok_root_4_2_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l suffix14023 = some suffix14056 := by decide +kernel

private theorem ok_root_4_2_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r suffix14056 = some suffix14089 := by decide +kernel

private theorem ok_root_4_2_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l suffix14089 = some suffix14122 := by decide +kernel

private theorem ok_root_4_2_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r suffix14122 = some suffix14144 := by decide +kernel

private theorem ok_root_4_2_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l suffix14144 = some suffix14145 := by decide +kernel

private theorem ok_root_4_2_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r suffix14145 = some suffix14146 := by decide +kernel

private theorem ok_root_4_2_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l suffix14146 = some suffix14147 := by decide +kernel

private theorem ok_root_4_2_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r suffix14147 = some suffix14148 := by decide +kernel

private theorem ok_root_4_2_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l suffix14148 = some suffix14180 := by decide +kernel

private theorem ok_root_4_2_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r suffix14180 = some suffix14213 := by decide +kernel

private theorem ok_root_4_2_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l suffix14213 = some suffix14236 := by decide +kernel

private theorem ok_root_4_2_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r suffix14236 = some suffix14265 := by decide +kernel

private theorem ok_root_4_2_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l suffix14265 = some suffix14266 := by decide +kernel

private theorem ok_root_4_2_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r suffix14266 = some suffix14267 := by decide +kernel

private theorem ok_root_4_2_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l suffix14267 = some suffix14268 := by decide +kernel

private theorem ok_root_4_2_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.l T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r suffix14268 = some suffix14269 := by decide +kernel

private theorem ok_root_4_2_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.l suffix14269 = some suffix14302 := by decide +kernel

private theorem ok_root_4_2_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.l T5_5.l.r suffix14302 = some suffix14335 := by decide +kernel

private theorem ok_root_4_2_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.l suffix14335 = some suffix14365 := by decide +kernel

private theorem ok_root_4_2_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.l T4_2.l.r T5_5.l.r suffix14365 = some suffix14392 := by decide +kernel

private theorem ok_root_4_2_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.l suffix14392 = some suffix14393 := by decide +kernel

private theorem ok_root_4_2_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.l T5_5.l.r suffix14393 = some suffix14394 := by decide +kernel

private theorem ok_root_4_2_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.l suffix14394 = some suffix14395 := by decide +kernel

private theorem ok_root_4_2_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.l T3_4.r.r T4_2.l.r T5_5.l.r suffix14395 = some suffix14396 := by decide +kernel

private theorem ok_root_4_2_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.l suffix14396 = some suffix14429 := by decide +kernel

private theorem ok_root_4_2_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.l T5_5.l.r suffix14429 = some suffix14462 := by decide +kernel

private theorem ok_root_4_2_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.l suffix14462 = some suffix14489 := by decide +kernel

private theorem ok_root_4_2_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.l T4_2.l.r T5_5.l.r suffix14489 = some suffix14522 := by decide +kernel

private theorem ok_root_4_2_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.l suffix14522 = some suffix14523 := by decide +kernel

private theorem ok_root_4_2_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.l T5_5.l.r suffix14523 = some suffix14524 := by decide +kernel

private theorem ok_root_4_2_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.l suffix14524 = some suffix14525 := by decide +kernel

private theorem ok_root_4_2_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_10.r.r T2_3.r.r T3_4.r.r T4_2.l.r T5_5.l.r suffix14525 = some suffix14526 := by decide +kernel

private theorem ok_root_4_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.l suffix14022 = some suffix14526 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.l suffix14023 = some suffix14526
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14269)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14056)
            · exact ok_root_4_2_5_b28_b0
            · exact ok_root_4_2_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14122)
            · exact ok_root_4_2_5_b28_b2
            · exact ok_root_4_2_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14145)
            · exact ok_root_4_2_5_b28_b4
            · exact ok_root_4_2_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14147)
            · exact ok_root_4_2_5_b28_b6
            · exact ok_root_4_2_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14180)
            · exact ok_root_4_2_5_b28_b8
            · exact ok_root_4_2_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14236)
            · exact ok_root_4_2_5_b28_b10
            · exact ok_root_4_2_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14266)
            · exact ok_root_4_2_5_b28_b12
            · exact ok_root_4_2_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14268)
            · exact ok_root_4_2_5_b28_b14
            · exact ok_root_4_2_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14302)
            · exact ok_root_4_2_5_b28_b16
            · exact ok_root_4_2_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14365)
            · exact ok_root_4_2_5_b28_b18
            · exact ok_root_4_2_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14393)
            · exact ok_root_4_2_5_b28_b20
            · exact ok_root_4_2_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14395)
            · exact ok_root_4_2_5_b28_b22
            · exact ok_root_4_2_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14429)
            · exact ok_root_4_2_5_b28_b24
            · exact ok_root_4_2_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14489)
            · exact ok_root_4_2_5_b28_b26
            · exact ok_root_4_2_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14523)
            · exact ok_root_4_2_5_b28_b28
            · exact ok_root_4_2_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14525)
            · exact ok_root_4_2_5_b28_b30
            · exact ok_root_4_2_5_b28_b31

private theorem ok_root_4_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.l T5_5.r suffix14526 = some suffix14659 := by decide +kernel

private theorem ok_root_4_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.l suffix14659 = some suffix14676 := by decide +kernel

private theorem ok_root_4_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_4.r T4_2.r T5_5.r suffix14676 = some suffix14680 := by decide +kernel

private theorem ok_root_4_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_5.v) T1_10 T2_3 T3_4 T4_2 T5_5 suffix12570 = some suffix14680 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_3 T3_4 T4_2 T5_5 suffix12571 = some suffix14680
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12913)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12639)
            · exact ok_root_4_2_5_b0
            · exact ok_root_4_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
            · exact ok_root_4_2_5_b2
            · exact ok_root_4_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
            · exact ok_root_4_2_5_b4
            · exact ok_root_4_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12676)
            · exact ok_root_4_2_5_b6
            · exact ok_root_4_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12803)
            · exact ok_root_4_2_5_b8
            · exact ok_root_4_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12810)
            · exact ok_root_4_2_5_b10
            · exact ok_root_4_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12907)
            · exact ok_root_4_2_5_b12
            · exact ok_root_4_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12912)
            · exact ok_root_4_2_5_b14
            · exact ok_root_4_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13126)
            · exact ok_root_4_2_5_b16
            · exact ok_root_4_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13130)
            · exact ok_root_4_2_5_b18
            · exact ok_root_4_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13314)
            · exact ok_root_4_2_5_b20
            · exact ok_root_4_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13319)
            · exact ok_root_4_2_5_b22
            · exact ok_root_4_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13896)
            · exact ok_root_4_2_5_b24
            · exact ok_root_4_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14020)
            · exact ok_root_4_2_5_b26
            · exact ok_root_4_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14526)
            · exact ok_root_4_2_5_b28
            · exact ok_root_4_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14676)
            · exact ok_root_4_2_5_b30
            · exact ok_root_4_2_5_b31

private theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix14680 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix14683 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix14683 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix14683 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2_10 : run_root_4_2 T5_10 suffix14683 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2_11 : run_root_4_2 T5_11 suffix14683 = some suffix14683 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix11607 = some suffix14683 := by
  have h12 : allH [] run_root_4_2 suffix14683 = some suffix14683 := rfl
  have h11 := prepend (f := run_root_4_2) ok_root_4_2_11 h12
  have h10 := prepend (f := run_root_4_2) ok_root_4_2_10 h11
  have h9 := prepend (f := run_root_4_2) ok_root_4_2_9 h10
  have h8 := prepend (f := run_root_4_2) ok_root_4_2_8 h9
  have h7 := prepend (f := run_root_4_2) ok_root_4_2_7 h8
  have h6 := prepend (f := run_root_4_2) ok_root_4_2_6 h7
  have h5 := prepend (f := run_root_4_2) ok_root_4_2_5 h6
  have h4 := prepend (f := run_root_4_2) ok_root_4_2_4 h5
  have h3 := prepend (f := run_root_4_2) ok_root_4_2_3 h4
  have h2 := prepend (f := run_root_4_2) ok_root_4_2_2 h3
  have h1 := prepend (f := run_root_4_2) ok_root_4_2_1 h2
  have h0 := prepend (f := run_root_4_2) ok_root_4_2_0 h1
  exact h0

private theorem ok_root_4_3 : run_root_4 T4_3 suffix14683 = some suffix14685 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix14685 = some suffix14685 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix14685 = some suffix14689 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14689 = some suffix14695 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix709 = some suffix14695 := by
  have h12 : allH [] run_root_4 suffix14695 = some suffix14695 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14695 = some suffix14744 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14744 = some suffix14754 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14754 = some suffix14767 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14767 = some suffix14798 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14798 = some suffix14817 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14817 = some suffix14824 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14824 = some suffix14833 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_3.v) T1_10 T2_3 L3 L4 L5 suffix0 = some suffix14833 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_3 L3 L4 L5 hs_10_3 = true := by
  rw [Replay10_03.original]
  exact Replay10_03.checked
#print axioms sub2_10_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
