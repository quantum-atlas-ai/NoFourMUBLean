import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell04_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_7.v).add v.v) T1_4 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix120 = some suffix285 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add v.v) T1_4 T2_7 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix285 = some suffix285 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix285 = some suffix287 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix287 = some suffix370 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_7 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix370 = some suffix370 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix370 = some suffix380 := by decide +kernel

private theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.l suffix381 = some suffix408 := by decide +kernel

private theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.r suffix408 = some suffix457 := by decide +kernel

private theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.l suffix457 = some suffix468 := by decide +kernel

private theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.r suffix468 = some suffix636 := by decide +kernel

private theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.l suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.r suffix637 = some suffix652 := by decide +kernel

private theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.l suffix652 = some suffix653 := by decide +kernel

private theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.r suffix653 = some suffix750 := by decide +kernel

private theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.l suffix750 = some suffix761 := by decide +kernel

private theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.r suffix761 = some suffix776 := by decide +kernel

private theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.l suffix776 = some suffix777 := by decide +kernel

private theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.r suffix777 = some suffix793 := by decide +kernel

private theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.l suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.r suffix794 = some suffix809 := by decide +kernel

private theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.l suffix809 = some suffix810 := by decide +kernel

private theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.r suffix810 = some suffix836 := by decide +kernel

private theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.l suffix836 = some suffix885 := by decide +kernel

private theorem ok_root_8_7_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l suffix886 = some suffix887 := by decide +kernel

private theorem ok_root_8_7_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r suffix887 = some suffix888 := by decide +kernel

private theorem ok_root_8_7_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l suffix888 = some suffix889 := by decide +kernel

private theorem ok_root_8_7_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r suffix889 = some suffix890 := by decide +kernel

private theorem ok_root_8_7_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_8_7_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r suffix891 = some suffix892 := by decide +kernel

private theorem ok_root_8_7_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_8_7_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r suffix893 = some suffix910 := by decide +kernel

private theorem ok_root_8_7_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l suffix910 = some suffix911 := by decide +kernel

private theorem ok_root_8_7_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r suffix911 = some suffix912 := by decide +kernel

private theorem ok_root_8_7_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l suffix912 = some suffix913 := by decide +kernel

private theorem ok_root_8_7_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r suffix913 = some suffix946 := by decide +kernel

private theorem ok_root_8_7_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l suffix946 = some suffix947 := by decide +kernel

private theorem ok_root_8_7_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r suffix947 = some suffix948 := by decide +kernel

private theorem ok_root_8_7_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l suffix948 = some suffix981 := by decide +kernel

private theorem ok_root_8_7_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r suffix981 = some suffix1014 := by decide +kernel

private theorem ok_root_8_7_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l suffix1014 = some suffix1015 := by decide +kernel

private theorem ok_root_8_7_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r suffix1015 = some suffix1016 := by decide +kernel

private theorem ok_root_8_7_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l suffix1016 = some suffix1017 := by decide +kernel

private theorem ok_root_8_7_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r suffix1017 = some suffix1018 := by decide +kernel

private theorem ok_root_8_7_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l suffix1018 = some suffix1019 := by decide +kernel

private theorem ok_root_8_7_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r suffix1019 = some suffix1020 := by decide +kernel

private theorem ok_root_8_7_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l suffix1020 = some suffix1021 := by decide +kernel

private theorem ok_root_8_7_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r suffix1021 = some suffix1022 := by decide +kernel

private theorem ok_root_8_7_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l suffix1022 = some suffix1023 := by decide +kernel

private theorem ok_root_8_7_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r suffix1023 = some suffix1024 := by decide +kernel

private theorem ok_root_8_7_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l suffix1024 = some suffix1057 := by decide +kernel

private theorem ok_root_8_7_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r suffix1057 = some suffix1089 := by decide +kernel

private theorem ok_root_8_7_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l suffix1089 = some suffix1106 := by decide +kernel

private theorem ok_root_8_7_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_8_7_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l suffix1107 = some suffix1140 := by decide +kernel

private theorem ok_root_8_7_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r suffix1140 = some suffix1173 := by decide +kernel

private theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.r suffix885 = some suffix1173 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.r suffix886 = some suffix1173
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_8_7_4_b17_b0
            · exact ok_root_8_7_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
            · exact ok_root_8_7_4_b17_b2
            · exact ok_root_8_7_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_8_7_4_b17_b4
            · exact ok_root_8_7_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_8_7_4_b17_b6
            · exact ok_root_8_7_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
            · exact ok_root_8_7_4_b17_b8
            · exact ok_root_8_7_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix913)
            · exact ok_root_8_7_4_b17_b10
            · exact ok_root_8_7_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_8_7_4_b17_b12
            · exact ok_root_8_7_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_8_7_4_b17_b14
            · exact ok_root_8_7_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_8_7_4_b17_b16
            · exact ok_root_8_7_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_8_7_4_b17_b18
            · exact ok_root_8_7_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
            · exact ok_root_8_7_4_b17_b20
            · exact ok_root_8_7_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_7_4_b17_b22
            · exact ok_root_8_7_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_8_7_4_b17_b24
            · exact ok_root_8_7_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_8_7_4_b17_b26
            · exact ok_root_8_7_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_8_7_4_b17_b28
            · exact ok_root_8_7_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_8_7_4_b17_b30
            · exact ok_root_8_7_4_b17_b31

private theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_4.l suffix1173 = some suffix1188 := by decide +kernel

private theorem ok_root_8_7_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.l suffix1189 = some suffix1190 := by decide +kernel

private theorem ok_root_8_7_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.r suffix1190 = some suffix1221 := by decide +kernel

private theorem ok_root_8_7_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.r T5_4.r.l suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_8_7_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.r T5_4.r.r suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_8_7_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.r.l T5_4.r.l suffix1223 = some suffix1254 := by decide +kernel

private theorem ok_root_8_7_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.r.l T5_4.r.r suffix1254 = some suffix1287 := by decide +kernel

private theorem ok_root_8_7_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.r.r T5_4.r.l suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_8_7_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.r.r T5_4.r.r suffix1288 = some suffix1315 := by decide +kernel

private theorem ok_root_8_7_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.r.l T5_4.r.l suffix1315 = some suffix1347 := by decide +kernel

private theorem ok_root_8_7_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.r.l T5_4.r.r suffix1347 = some suffix1380 := by decide +kernel

private theorem ok_root_8_7_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.r.r T5_4.r.l suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_8_7_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.r.r T5_4.r.r suffix1381 = some suffix1382 := by decide +kernel

private theorem ok_root_8_7_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.r.l T5_4.r.l suffix1382 = some suffix1415 := by decide +kernel

private theorem ok_root_8_7_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.r.l T5_4.r.r suffix1415 = some suffix1448 := by decide +kernel

private theorem ok_root_8_7_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.r.r T5_4.r.l suffix1448 = some suffix1449 := by decide +kernel

private theorem ok_root_8_7_4_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.r.r T5_4.r.r suffix1449 = some suffix1482 := by decide +kernel

private theorem ok_root_8_7_4_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.l suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_8_7_4_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.r suffix1483 = some suffix1484 := by decide +kernel

private theorem ok_root_8_7_4_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.r.r T5_4.r.l suffix1484 = some suffix1485 := by decide +kernel

private theorem ok_root_8_7_4_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.r.r T5_4.r.r suffix1485 = some suffix1486 := by decide +kernel

private theorem ok_root_8_7_4_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.r.l T5_4.r.l suffix1486 = some suffix1487 := by decide +kernel

private theorem ok_root_8_7_4_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.r.l T5_4.r.r suffix1487 = some suffix1488 := by decide +kernel

private theorem ok_root_8_7_4_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.r.r T5_4.r.l suffix1488 = some suffix1489 := by decide +kernel

private theorem ok_root_8_7_4_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.r.r T5_4.r.r suffix1489 = some suffix1490 := by decide +kernel

private theorem ok_root_8_7_4_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.r.l T5_4.r.l suffix1490 = some suffix1517 := by decide +kernel

private theorem ok_root_8_7_4_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.r.l T5_4.r.r suffix1517 = some suffix1550 := by decide +kernel

private theorem ok_root_8_7_4_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.r.r T5_4.r.l suffix1550 = some suffix1551 := by decide +kernel

private theorem ok_root_8_7_4_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.r.r T5_4.r.r suffix1551 = some suffix1552 := by decide +kernel

private theorem ok_root_8_7_4_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.r.l T5_4.r.l suffix1552 = some suffix1585 := by decide +kernel

private theorem ok_root_8_7_4_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.r.l T5_4.r.r suffix1585 = some suffix1618 := by decide +kernel

private theorem ok_root_8_7_4_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.r.r T5_4.r.l suffix1618 = some suffix1619 := by decide +kernel

private theorem ok_root_8_7_4_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.r.r T5_4.r.r suffix1619 = some suffix1652 := by decide +kernel

private theorem ok_root_8_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_4.r suffix1188 = some suffix1652 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.l T4_7.r T5_4.r suffix1189 = some suffix1652
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
            · exact ok_root_8_7_4_b19_b0
            · exact ok_root_8_7_4_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_8_7_4_b19_b2
            · exact ok_root_8_7_4_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1254)
            · exact ok_root_8_7_4_b19_b4
            · exact ok_root_8_7_4_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_8_7_4_b19_b6
            · exact ok_root_8_7_4_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_8_7_4_b19_b8
            · exact ok_root_8_7_4_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_8_7_4_b19_b10
            · exact ok_root_8_7_4_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_8_7_4_b19_b12
            · exact ok_root_8_7_4_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_8_7_4_b19_b14
            · exact ok_root_8_7_4_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_8_7_4_b19_b16
            · exact ok_root_8_7_4_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
            · exact ok_root_8_7_4_b19_b18
            · exact ok_root_8_7_4_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_8_7_4_b19_b20
            · exact ok_root_8_7_4_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_8_7_4_b19_b22
            · exact ok_root_8_7_4_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
            · exact ok_root_8_7_4_b19_b24
            · exact ok_root_8_7_4_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
            · exact ok_root_8_7_4_b19_b26
            · exact ok_root_8_7_4_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
            · exact ok_root_8_7_4_b19_b28
            · exact ok_root_8_7_4_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1619)
            · exact ok_root_8_7_4_b19_b30
            · exact ok_root_8_7_4_b19_b31

private theorem ok_root_8_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_4.l suffix1652 = some suffix1667 := by decide +kernel

private theorem ok_root_8_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_4.r suffix1667 = some suffix1776 := by decide +kernel

private theorem ok_root_8_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_4.l suffix1776 = some suffix1791 := by decide +kernel

private theorem ok_root_8_7_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix1792 = some suffix1793 := by decide +kernel

private theorem ok_root_8_7_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix1793 = some suffix1794 := by decide +kernel

private theorem ok_root_8_7_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix1794 = some suffix1795 := by decide +kernel

private theorem ok_root_8_7_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1795 = some suffix1796 := by decide +kernel

private theorem ok_root_8_7_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix1796 = some suffix1797 := by decide +kernel

private theorem ok_root_8_7_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix1797 = some suffix1798 := by decide +kernel

private theorem ok_root_8_7_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix1798 = some suffix1799 := by decide +kernel

private theorem ok_root_8_7_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix1799 = some suffix1800 := by decide +kernel

private theorem ok_root_8_7_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix1800 = some suffix1833 := by decide +kernel

private theorem ok_root_8_7_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix1833 = some suffix1866 := by decide +kernel

private theorem ok_root_8_7_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix1866 = some suffix1898 := by decide +kernel

private theorem ok_root_8_7_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix1898 = some suffix1931 := by decide +kernel

private theorem ok_root_8_7_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix1931 = some suffix1932 := by decide +kernel

private theorem ok_root_8_7_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix1932 = some suffix1962 := by decide +kernel

private theorem ok_root_8_7_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix1962 = some suffix1963 := by decide +kernel

private theorem ok_root_8_7_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix1963 = some suffix1996 := by decide +kernel

private theorem ok_root_8_7_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix1996 = some suffix1997 := by decide +kernel

private theorem ok_root_8_7_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix1997 = some suffix1998 := by decide +kernel

private theorem ok_root_8_7_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix1998 = some suffix1999 := by decide +kernel

private theorem ok_root_8_7_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1999 = some suffix2000 := by decide +kernel

private theorem ok_root_8_7_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix2000 = some suffix2001 := by decide +kernel

private theorem ok_root_8_7_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix2001 = some suffix2002 := by decide +kernel

private theorem ok_root_8_7_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix2002 = some suffix2003 := by decide +kernel

private theorem ok_root_8_7_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix2003 = some suffix2004 := by decide +kernel

private theorem ok_root_8_7_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix2004 = some suffix2037 := by decide +kernel

private theorem ok_root_8_7_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix2037 = some suffix2070 := by decide +kernel

private theorem ok_root_8_7_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix2070 = some suffix2101 := by decide +kernel

private theorem ok_root_8_7_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix2101 = some suffix2134 := by decide +kernel

private theorem ok_root_8_7_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix2134 = some suffix2135 := by decide +kernel

private theorem ok_root_8_7_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix2135 = some suffix2136 := by decide +kernel

private theorem ok_root_8_7_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix2136 = some suffix2137 := by decide +kernel

private theorem ok_root_8_7_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix2137 = some suffix2170 := by decide +kernel

private theorem ok_root_8_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_4.r suffix1791 = some suffix2170 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.r T4_7.r T5_4.r suffix1792 = some suffix2170
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1996)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
            · exact ok_root_8_7_4_b23_b0
            · exact ok_root_8_7_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_8_7_4_b23_b2
            · exact ok_root_8_7_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1798)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
            · exact ok_root_8_7_4_b23_b4
            · exact ok_root_8_7_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1799)
            · exact ok_root_8_7_4_b23_b6
            · exact ok_root_8_7_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_8_7_4_b23_b8
            · exact ok_root_8_7_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
            · exact ok_root_8_7_4_b23_b10
            · exact ok_root_8_7_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
            · exact ok_root_8_7_4_b23_b12
            · exact ok_root_8_7_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_8_7_4_b23_b14
            · exact ok_root_8_7_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
            · exact ok_root_8_7_4_b23_b16
            · exact ok_root_8_7_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_8_7_4_b23_b18
            · exact ok_root_8_7_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_8_7_4_b23_b20
            · exact ok_root_8_7_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_8_7_4_b23_b22
            · exact ok_root_8_7_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2037)
            · exact ok_root_8_7_4_b23_b24
            · exact ok_root_8_7_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_8_7_4_b23_b26
            · exact ok_root_8_7_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
            · exact ok_root_8_7_4_b23_b28
            · exact ok_root_8_7_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_8_7_4_b23_b30
            · exact ok_root_8_7_4_b23_b31

private theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.l suffix2170 = some suffix2338 := by decide +kernel

private theorem ok_root_8_7_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l suffix2339 = some suffix2340 := by decide +kernel

private theorem ok_root_8_7_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r suffix2340 = some suffix2341 := by decide +kernel

private theorem ok_root_8_7_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l suffix2341 = some suffix2373 := by decide +kernel

private theorem ok_root_8_7_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r suffix2373 = some suffix2400 := by decide +kernel

private theorem ok_root_8_7_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l suffix2400 = some suffix2431 := by decide +kernel

private theorem ok_root_8_7_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_8_7_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l suffix2432 = some suffix2465 := by decide +kernel

private theorem ok_root_8_7_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r suffix2465 = some suffix2498 := by decide +kernel

private theorem ok_root_8_7_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l suffix2498 = some suffix2499 := by decide +kernel

private theorem ok_root_8_7_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r suffix2499 = some suffix2500 := by decide +kernel

private theorem ok_root_8_7_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l suffix2500 = some suffix2501 := by decide +kernel

private theorem ok_root_8_7_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r suffix2501 = some suffix2502 := by decide +kernel

private theorem ok_root_8_7_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l suffix2502 = some suffix2503 := by decide +kernel

private theorem ok_root_8_7_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r suffix2503 = some suffix2504 := by decide +kernel

private theorem ok_root_8_7_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l suffix2504 = some suffix2505 := by decide +kernel

private theorem ok_root_8_7_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r suffix2505 = some suffix2506 := by decide +kernel

private theorem ok_root_8_7_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.l suffix2506 = some suffix2537 := by decide +kernel

private theorem ok_root_8_7_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.l T5_4.r.r suffix2537 = some suffix2538 := by decide +kernel

private theorem ok_root_8_7_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.l suffix2538 = some suffix2571 := by decide +kernel

private theorem ok_root_8_7_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.l.r T5_4.r.r suffix2571 = some suffix2604 := by decide +kernel

private theorem ok_root_8_7_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.l suffix2604 = some suffix2637 := by decide +kernel

private theorem ok_root_8_7_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.l T5_4.r.r suffix2637 = some suffix2638 := by decide +kernel

private theorem ok_root_8_7_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.l suffix2638 = some suffix2671 := by decide +kernel

private theorem ok_root_8_7_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.l.r T5_4.r.r suffix2671 = some suffix2704 := by decide +kernel

private theorem ok_root_8_7_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.l suffix2704 = some suffix2705 := by decide +kernel

private theorem ok_root_8_7_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.l T5_4.r.r suffix2705 = some suffix2706 := by decide +kernel

private theorem ok_root_8_7_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.l suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_8_7_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.l.r T5_4.r.r suffix2707 = some suffix2708 := by decide +kernel

private theorem ok_root_8_7_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.l suffix2708 = some suffix2735 := by decide +kernel

private theorem ok_root_8_7_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.l T5_4.r.r suffix2735 = some suffix2736 := by decide +kernel

private theorem ok_root_8_7_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.l suffix2736 = some suffix2769 := by decide +kernel

private theorem ok_root_8_7_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.l.r T5_4.r.r suffix2769 = some suffix2802 := by decide +kernel

private theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.r suffix2338 = some suffix2802 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.l T4_7.l T5_4.r suffix2339 = some suffix2802
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_8_7_4_b25_b0
            · exact ok_root_8_7_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
            · exact ok_root_8_7_4_b25_b2
            · exact ok_root_8_7_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_8_7_4_b25_b4
            · exact ok_root_8_7_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2465)
            · exact ok_root_8_7_4_b25_b6
            · exact ok_root_8_7_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2499)
            · exact ok_root_8_7_4_b25_b8
            · exact ok_root_8_7_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_8_7_4_b25_b10
            · exact ok_root_8_7_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_8_7_4_b25_b12
            · exact ok_root_8_7_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_8_7_4_b25_b14
            · exact ok_root_8_7_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_8_7_4_b25_b16
            · exact ok_root_8_7_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
            · exact ok_root_8_7_4_b25_b18
            · exact ok_root_8_7_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_8_7_4_b25_b20
            · exact ok_root_8_7_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_8_7_4_b25_b22
            · exact ok_root_8_7_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_8_7_4_b25_b24
            · exact ok_root_8_7_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_8_7_4_b25_b26
            · exact ok_root_8_7_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
            · exact ok_root_8_7_4_b25_b28
            · exact ok_root_8_7_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
            · exact ok_root_8_7_4_b25_b30
            · exact ok_root_8_7_4_b25_b31

private theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.l suffix2802 = some suffix2818 := by decide +kernel

private theorem ok_root_8_7_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l suffix2819 = some suffix2820 := by decide +kernel

private theorem ok_root_8_7_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r suffix2820 = some suffix2821 := by decide +kernel

private theorem ok_root_8_7_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l suffix2821 = some suffix2822 := by decide +kernel

private theorem ok_root_8_7_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r suffix2822 = some suffix2823 := by decide +kernel

private theorem ok_root_8_7_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l suffix2823 = some suffix2856 := by decide +kernel

private theorem ok_root_8_7_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r suffix2856 = some suffix2889 := by decide +kernel

private theorem ok_root_8_7_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l suffix2889 = some suffix2890 := by decide +kernel

private theorem ok_root_8_7_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r suffix2890 = some suffix2923 := by decide +kernel

private theorem ok_root_8_7_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l suffix2923 = some suffix2924 := by decide +kernel

private theorem ok_root_8_7_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r suffix2924 = some suffix2925 := by decide +kernel

private theorem ok_root_8_7_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l suffix2925 = some suffix2925 := by decide +kernel

private theorem ok_root_8_7_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r suffix2925 = some suffix2926 := by decide +kernel

private theorem ok_root_8_7_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l suffix2926 = some suffix2927 := by decide +kernel

private theorem ok_root_8_7_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r suffix2927 = some suffix2957 := by decide +kernel

private theorem ok_root_8_7_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l suffix2957 = some suffix2958 := by decide +kernel

private theorem ok_root_8_7_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r suffix2958 = some suffix2959 := by decide +kernel

private theorem ok_root_8_7_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.l suffix2959 = some suffix2960 := by decide +kernel

private theorem ok_root_8_7_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.l T5_4.r.r suffix2960 = some suffix2961 := by decide +kernel

private theorem ok_root_8_7_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.l suffix2961 = some suffix2962 := by decide +kernel

private theorem ok_root_8_7_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.l T4_7.r.r T5_4.r.r suffix2962 = some suffix2963 := by decide +kernel

private theorem ok_root_8_7_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.l suffix2963 = some suffix2996 := by decide +kernel

private theorem ok_root_8_7_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.l T5_4.r.r suffix2996 = some suffix3029 := by decide +kernel

private theorem ok_root_8_7_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.l suffix3029 = some suffix3059 := by decide +kernel

private theorem ok_root_8_7_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.l.r T4_7.r.r T5_4.r.r suffix3059 = some suffix3092 := by decide +kernel

private theorem ok_root_8_7_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.l suffix3092 = some suffix3093 := by decide +kernel

private theorem ok_root_8_7_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.l T5_4.r.r suffix3093 = some suffix3094 := by decide +kernel

private theorem ok_root_8_7_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.l suffix3094 = some suffix3095 := by decide +kernel

private theorem ok_root_8_7_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.l T4_7.r.r T5_4.r.r suffix3095 = some suffix3096 := by decide +kernel

private theorem ok_root_8_7_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.l suffix3096 = some suffix3129 := by decide +kernel

private theorem ok_root_8_7_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.l T5_4.r.r suffix3129 = some suffix3162 := by decide +kernel

private theorem ok_root_8_7_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.l suffix3162 = some suffix3163 := by decide +kernel

private theorem ok_root_8_7_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.l.r T4_7.r.r T5_4.r.r suffix3163 = some suffix3195 := by decide +kernel

private theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.r suffix2818 = some suffix3195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.l T4_7.r T5_4.r suffix2819 = some suffix3195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2923)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_8_7_4_b27_b0
            · exact ok_root_8_7_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2822)
            · exact ok_root_8_7_4_b27_b2
            · exact ok_root_8_7_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_8_7_4_b27_b4
            · exact ok_root_8_7_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_8_7_4_b27_b6
            · exact ok_root_8_7_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
            · exact ok_root_8_7_4_b27_b8
            · exact ok_root_8_7_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
            · exact ok_root_8_7_4_b27_b10
            · exact ok_root_8_7_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_8_7_4_b27_b12
            · exact ok_root_8_7_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_8_7_4_b27_b14
            · exact ok_root_8_7_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2960)
            · exact ok_root_8_7_4_b27_b16
            · exact ok_root_8_7_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_8_7_4_b27_b18
            · exact ok_root_8_7_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_7_4_b27_b20
            · exact ok_root_8_7_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_8_7_4_b27_b22
            · exact ok_root_8_7_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_8_7_4_b27_b24
            · exact ok_root_8_7_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_8_7_4_b27_b26
            · exact ok_root_8_7_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_8_7_4_b27_b28
            · exact ok_root_8_7_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3163)
            · exact ok_root_8_7_4_b27_b30
            · exact ok_root_8_7_4_b27_b31

private theorem ok_root_8_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_4.l suffix3195 = some suffix3292 := by decide +kernel

private theorem ok_root_8_7_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix3293 = some suffix3294 := by decide +kernel

private theorem ok_root_8_7_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix3294 = some suffix3295 := by decide +kernel

private theorem ok_root_8_7_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix3295 = some suffix3328 := by decide +kernel

private theorem ok_root_8_7_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix3328 = some suffix3361 := by decide +kernel

private theorem ok_root_8_7_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix3361 = some suffix3362 := by decide +kernel

private theorem ok_root_8_7_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix3362 = some suffix3363 := by decide +kernel

private theorem ok_root_8_7_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_8_7_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_8_7_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix3365 = some suffix3366 := by decide +kernel

private theorem ok_root_8_7_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix3366 = some suffix3367 := by decide +kernel

private theorem ok_root_8_7_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix3367 = some suffix3399 := by decide +kernel

private theorem ok_root_8_7_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix3399 = some suffix3430 := by decide +kernel

private theorem ok_root_8_7_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix3430 = some suffix3431 := by decide +kernel

private theorem ok_root_8_7_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix3431 = some suffix3432 := by decide +kernel

private theorem ok_root_8_7_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix3432 = some suffix3433 := by decide +kernel

private theorem ok_root_8_7_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix3433 = some suffix3434 := by decide +kernel

private theorem ok_root_8_7_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix3434 = some suffix3435 := by decide +kernel

private theorem ok_root_8_7_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix3435 = some suffix3436 := by decide +kernel

private theorem ok_root_8_7_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix3436 = some suffix3469 := by decide +kernel

private theorem ok_root_8_7_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix3469 = some suffix3502 := by decide +kernel

private theorem ok_root_8_7_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix3502 = some suffix3503 := by decide +kernel

private theorem ok_root_8_7_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix3503 = some suffix3504 := by decide +kernel

private theorem ok_root_8_7_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix3504 = some suffix3534 := by decide +kernel

private theorem ok_root_8_7_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix3534 = some suffix3535 := by decide +kernel

private theorem ok_root_8_7_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix3535 = some suffix3536 := by decide +kernel

private theorem ok_root_8_7_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix3536 = some suffix3537 := by decide +kernel

private theorem ok_root_8_7_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix3537 = some suffix3570 := by decide +kernel

private theorem ok_root_8_7_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix3570 = some suffix3603 := by decide +kernel

private theorem ok_root_8_7_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix3603 = some suffix3604 := by decide +kernel

private theorem ok_root_8_7_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix3604 = some suffix3605 := by decide +kernel

private theorem ok_root_8_7_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix3605 = some suffix3638 := by decide +kernel

private theorem ok_root_8_7_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix3638 = some suffix3671 := by decide +kernel

private theorem ok_root_8_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_4.r suffix3292 = some suffix3671 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_7.l T5_4.r suffix3293 = some suffix3671
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3434)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_8_7_4_b29_b0
            · exact ok_root_8_7_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3328)
            · exact ok_root_8_7_4_b29_b2
            · exact ok_root_8_7_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_8_7_4_b29_b4
            · exact ok_root_8_7_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3364)
            · exact ok_root_8_7_4_b29_b6
            · exact ok_root_8_7_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_8_7_4_b29_b8
            · exact ok_root_8_7_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
            · exact ok_root_8_7_4_b29_b10
            · exact ok_root_8_7_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
            · exact ok_root_8_7_4_b29_b12
            · exact ok_root_8_7_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
            · exact ok_root_8_7_4_b29_b14
            · exact ok_root_8_7_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3435)
            · exact ok_root_8_7_4_b29_b16
            · exact ok_root_8_7_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3469)
            · exact ok_root_8_7_4_b29_b18
            · exact ok_root_8_7_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_8_7_4_b29_b20
            · exact ok_root_8_7_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3534)
            · exact ok_root_8_7_4_b29_b22
            · exact ok_root_8_7_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_8_7_4_b29_b24
            · exact ok_root_8_7_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_8_7_4_b29_b26
            · exact ok_root_8_7_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3604)
            · exact ok_root_8_7_4_b29_b28
            · exact ok_root_8_7_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
            · exact ok_root_8_7_4_b29_b30
            · exact ok_root_8_7_4_b29_b31

private theorem ok_root_8_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_4.l suffix3671 = some suffix3697 := by decide +kernel

private theorem ok_root_8_7_4_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.l suffix3698 = some suffix3731 := by decide +kernel

private theorem ok_root_8_7_4_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.r suffix3731 = some suffix3764 := by decide +kernel

private theorem ok_root_8_7_4_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.l suffix3764 = some suffix3797 := by decide +kernel

private theorem ok_root_8_7_4_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.r suffix3797 = some suffix3830 := by decide +kernel

private theorem ok_root_8_7_4_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.l suffix3830 = some suffix3831 := by decide +kernel

private theorem ok_root_8_7_4_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.r suffix3831 = some suffix3864 := by decide +kernel

private theorem ok_root_8_7_4_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.l suffix3864 = some suffix3865 := by decide +kernel

private theorem ok_root_8_7_4_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.r suffix3865 = some suffix3898 := by decide +kernel

private theorem ok_root_8_7_4_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.l suffix3898 = some suffix3931 := by decide +kernel

private theorem ok_root_8_7_4_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.r suffix3931 = some suffix3964 := by decide +kernel

private theorem ok_root_8_7_4_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.l suffix3964 = some suffix3965 := by decide +kernel

private theorem ok_root_8_7_4_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.r suffix3965 = some suffix3998 := by decide +kernel

private theorem ok_root_8_7_4_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.l suffix3998 = some suffix3999 := by decide +kernel

private theorem ok_root_8_7_4_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.r suffix3999 = some suffix4032 := by decide +kernel

private theorem ok_root_8_7_4_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.l suffix4032 = some suffix4033 := by decide +kernel

private theorem ok_root_8_7_4_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.r suffix4033 = some suffix4066 := by decide +kernel

private theorem ok_root_8_7_4_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.l suffix4066 = some suffix4099 := by decide +kernel

private theorem ok_root_8_7_4_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_4.r.r suffix4099 = some suffix4132 := by decide +kernel

private theorem ok_root_8_7_4_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.l suffix4132 = some suffix4165 := by decide +kernel

private theorem ok_root_8_7_4_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_4.r.r suffix4165 = some suffix4198 := by decide +kernel

private theorem ok_root_8_7_4_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.l suffix4198 = some suffix4231 := by decide +kernel

private theorem ok_root_8_7_4_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_4.r.r suffix4231 = some suffix4264 := by decide +kernel

private theorem ok_root_8_7_4_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.l suffix4264 = some suffix4297 := by decide +kernel

private theorem ok_root_8_7_4_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_4.r.r suffix4297 = some suffix4330 := by decide +kernel

private theorem ok_root_8_7_4_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.l suffix4330 = some suffix4363 := by decide +kernel

private theorem ok_root_8_7_4_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_4.r.r suffix4363 = some suffix4396 := by decide +kernel

private theorem ok_root_8_7_4_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.l suffix4396 = some suffix4429 := by decide +kernel

private theorem ok_root_8_7_4_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_4.r.r suffix4429 = some suffix4462 := by decide +kernel

private theorem ok_root_8_7_4_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.l suffix4462 = some suffix4495 := by decide +kernel

private theorem ok_root_8_7_4_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_4.r.r suffix4495 = some suffix4528 := by decide +kernel

private theorem ok_root_8_7_4_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.l suffix4528 = some suffix4561 := by decide +kernel

private theorem ok_root_8_7_4_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_4.r.r suffix4561 = some suffix4594 := by decide +kernel

private theorem ok_root_8_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_4.r suffix3697 = some suffix4594 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_7.r T5_4.r suffix3698 = some suffix4594
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3830)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3731)
            · exact ok_root_8_7_4_b31_b0
            · exact ok_root_8_7_4_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3797)
            · exact ok_root_8_7_4_b31_b2
            · exact ok_root_8_7_4_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
            · exact ok_root_8_7_4_b31_b4
            · exact ok_root_8_7_4_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3865)
            · exact ok_root_8_7_4_b31_b6
            · exact ok_root_8_7_4_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
            · exact ok_root_8_7_4_b31_b8
            · exact ok_root_8_7_4_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
            · exact ok_root_8_7_4_b31_b10
            · exact ok_root_8_7_4_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
            · exact ok_root_8_7_4_b31_b12
            · exact ok_root_8_7_4_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4033)
            · exact ok_root_8_7_4_b31_b14
            · exact ok_root_8_7_4_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_8_7_4_b31_b16
            · exact ok_root_8_7_4_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_8_7_4_b31_b18
            · exact ok_root_8_7_4_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
            · exact ok_root_8_7_4_b31_b20
            · exact ok_root_8_7_4_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
            · exact ok_root_8_7_4_b31_b22
            · exact ok_root_8_7_4_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
            · exact ok_root_8_7_4_b31_b24
            · exact ok_root_8_7_4_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4429)
            · exact ok_root_8_7_4_b31_b26
            · exact ok_root_8_7_4_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4495)
            · exact ok_root_8_7_4_b31_b28
            · exact ok_root_8_7_4_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4561)
            · exact ok_root_8_7_4_b31_b30
            · exact ok_root_8_7_4_b31_b31

private theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_4 T2_7 T3_8 T4_7 T5_4 suffix380 = some suffix4594 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_7 T5_4 suffix381 = some suffix4594
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix750)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3697)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

private theorem ok_root_8_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.l suffix4595 = some suffix4602 := by decide +kernel

private theorem ok_root_8_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_5.r suffix4602 = some suffix4602 := by decide +kernel

private theorem ok_root_8_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.l suffix4602 = some suffix4709 := by decide +kernel

private theorem ok_root_8_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_5.r suffix4709 = some suffix4710 := by decide +kernel

private theorem ok_root_8_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.l suffix4710 = some suffix4713 := by decide +kernel

private theorem ok_root_8_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_5.r suffix4713 = some suffix4713 := by decide +kernel

private theorem ok_root_8_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.l suffix4713 = some suffix4852 := by decide +kernel

private theorem ok_root_8_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_5.r suffix4852 = some suffix4854 := by decide +kernel

private theorem ok_root_8_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.l suffix4854 = some suffix4858 := by decide +kernel

private theorem ok_root_8_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_5.r suffix4858 = some suffix4858 := by decide +kernel

private theorem ok_root_8_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.l suffix4858 = some suffix4865 := by decide +kernel

private theorem ok_root_8_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_5.r suffix4865 = some suffix4865 := by decide +kernel

private theorem ok_root_8_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.l suffix4865 = some suffix4866 := by decide +kernel

private theorem ok_root_8_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_5.r suffix4866 = some suffix4866 := by decide +kernel

private theorem ok_root_8_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.l suffix4866 = some suffix4949 := by decide +kernel

private theorem ok_root_8_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_5.r suffix4949 = some suffix4952 := by decide +kernel

private theorem ok_root_8_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.l suffix4952 = some suffix4991 := by decide +kernel

private theorem ok_root_8_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_5.r suffix4991 = some suffix4992 := by decide +kernel

private theorem ok_root_8_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.l suffix4992 = some suffix5230 := by decide +kernel

private theorem ok_root_8_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_5.r suffix5230 = some suffix5233 := by decide +kernel

private theorem ok_root_8_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.l suffix5233 = some suffix5242 := by decide +kernel

private theorem ok_root_8_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.l T5_5.r suffix5242 = some suffix5242 := by decide +kernel

private theorem ok_root_8_7_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5243 = some suffix5244 := by decide +kernel

private theorem ok_root_8_7_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5244 = some suffix5245 := by decide +kernel

private theorem ok_root_8_7_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5245 = some suffix5266 := by decide +kernel

private theorem ok_root_8_7_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5266 = some suffix5267 := by decide +kernel

private theorem ok_root_8_7_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix5267 = some suffix5268 := by decide +kernel

private theorem ok_root_8_7_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix5268 = some suffix5268 := by decide +kernel

private theorem ok_root_8_7_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix5268 = some suffix5269 := by decide +kernel

private theorem ok_root_8_7_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix5269 = some suffix5270 := by decide +kernel

private theorem ok_root_8_7_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix5270 = some suffix5303 := by decide +kernel

private theorem ok_root_8_7_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix5303 = some suffix5313 := by decide +kernel

private theorem ok_root_8_7_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix5313 = some suffix5346 := by decide +kernel

private theorem ok_root_8_7_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix5346 = some suffix5373 := by decide +kernel

private theorem ok_root_8_7_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix5373 = some suffix5374 := by decide +kernel

private theorem ok_root_8_7_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix5374 = some suffix5375 := by decide +kernel

private theorem ok_root_8_7_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix5375 = some suffix5408 := by decide +kernel

private theorem ok_root_8_7_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix5408 = some suffix5428 := by decide +kernel

private theorem ok_root_8_7_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5428 = some suffix5429 := by decide +kernel

private theorem ok_root_8_7_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5429 = some suffix5430 := by decide +kernel

private theorem ok_root_8_7_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5430 = some suffix5431 := by decide +kernel

private theorem ok_root_8_7_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5431 = some suffix5432 := by decide +kernel

private theorem ok_root_8_7_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix5432 = some suffix5433 := by decide +kernel

private theorem ok_root_8_7_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_8_7_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix5433 = some suffix5434 := by decide +kernel

private theorem ok_root_8_7_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix5434 = some suffix5434 := by decide +kernel

private theorem ok_root_8_7_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix5434 = some suffix5466 := by decide +kernel

private theorem ok_root_8_7_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix5466 = some suffix5467 := by decide +kernel

private theorem ok_root_8_7_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix5467 = some suffix5500 := by decide +kernel

private theorem ok_root_8_7_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix5500 = some suffix5525 := by decide +kernel

private theorem ok_root_8_7_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix5525 = some suffix5526 := by decide +kernel

private theorem ok_root_8_7_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix5526 = some suffix5527 := by decide +kernel

private theorem ok_root_8_7_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix5527 = some suffix5559 := by decide +kernel

private theorem ok_root_8_7_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix5559 = some suffix5575 := by decide +kernel

private theorem ok_root_8_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.l suffix5242 = some suffix5575 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.l suffix5243 = some suffix5575
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_8_7_5_b22_b0
            · exact ok_root_8_7_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5266)
            · exact ok_root_8_7_5_b22_b2
            · exact ok_root_8_7_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
            · exact ok_root_8_7_5_b22_b4
            · exact ok_root_8_7_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
            · exact ok_root_8_7_5_b22_b6
            · exact ok_root_8_7_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
            · exact ok_root_8_7_5_b22_b8
            · exact ok_root_8_7_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_8_7_5_b22_b10
            · exact ok_root_8_7_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5374)
            · exact ok_root_8_7_5_b22_b12
            · exact ok_root_8_7_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
            · exact ok_root_8_7_5_b22_b14
            · exact ok_root_8_7_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
            · exact ok_root_8_7_5_b22_b16
            · exact ok_root_8_7_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
            · exact ok_root_8_7_5_b22_b18
            · exact ok_root_8_7_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
            · exact ok_root_8_7_5_b22_b20
            · exact ok_root_8_7_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
            · exact ok_root_8_7_5_b22_b22
            · exact ok_root_8_7_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5466)
            · exact ok_root_8_7_5_b22_b24
            · exact ok_root_8_7_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5500)
            · exact ok_root_8_7_5_b22_b26
            · exact ok_root_8_7_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5526)
            · exact ok_root_8_7_5_b22_b28
            · exact ok_root_8_7_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5559)
            · exact ok_root_8_7_5_b22_b30
            · exact ok_root_8_7_5_b22_b31

private theorem ok_root_8_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_7.r T5_5.r suffix5575 = some suffix5580 := by decide +kernel

private theorem ok_root_8_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.l suffix5580 = some suffix5622 := by decide +kernel

private theorem ok_root_8_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.l T5_5.r suffix5622 = some suffix5623 := by decide +kernel

private theorem ok_root_8_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.l suffix5623 = some suffix5871 := by decide +kernel

private theorem ok_root_8_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_7.r T5_5.r suffix5871 = some suffix5876 := by decide +kernel

private theorem ok_root_8_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.l suffix5876 = some suffix5893 := by decide +kernel

private theorem ok_root_8_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.r suffix5893 = some suffix5894 := by decide +kernel

private theorem ok_root_8_7_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5895 = some suffix5928 := by decide +kernel

private theorem ok_root_8_7_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5928 = some suffix5947 := by decide +kernel

private theorem ok_root_8_7_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5947 = some suffix5980 := by decide +kernel

private theorem ok_root_8_7_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5980 = some suffix6011 := by decide +kernel

private theorem ok_root_8_7_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix6011 = some suffix6043 := by decide +kernel

private theorem ok_root_8_7_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix6043 = some suffix6044 := by decide +kernel

private theorem ok_root_8_7_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix6044 = some suffix6077 := by decide +kernel

private theorem ok_root_8_7_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix6077 = some suffix6109 := by decide +kernel

private theorem ok_root_8_7_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix6109 = some suffix6141 := by decide +kernel

private theorem ok_root_8_7_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix6141 = some suffix6142 := by decide +kernel

private theorem ok_root_8_7_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix6142 = some suffix6173 := by decide +kernel

private theorem ok_root_8_7_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix6173 = some suffix6190 := by decide +kernel

private theorem ok_root_8_7_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix6190 = some suffix6222 := by decide +kernel

private theorem ok_root_8_7_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix6222 = some suffix6223 := by decide +kernel

private theorem ok_root_8_7_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix6223 = some suffix6256 := by decide +kernel

private theorem ok_root_8_7_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix6256 = some suffix6287 := by decide +kernel

private theorem ok_root_8_7_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix6287 = some suffix6320 := by decide +kernel

private theorem ok_root_8_7_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix6320 = some suffix6345 := by decide +kernel

private theorem ok_root_8_7_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix6345 = some suffix6378 := by decide +kernel

private theorem ok_root_8_7_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix6378 = some suffix6411 := by decide +kernel

private theorem ok_root_8_7_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix6411 = some suffix6444 := by decide +kernel

private theorem ok_root_8_7_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix6444 = some suffix6445 := by decide +kernel

private theorem ok_root_8_7_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix6445 = some suffix6478 := by decide +kernel

private theorem ok_root_8_7_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix6478 = some suffix6511 := by decide +kernel

private theorem ok_root_8_7_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix6511 = some suffix6544 := by decide +kernel

private theorem ok_root_8_7_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix6544 = some suffix6545 := by decide +kernel

private theorem ok_root_8_7_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix6545 = some suffix6578 := by decide +kernel

private theorem ok_root_8_7_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix6578 = some suffix6611 := by decide +kernel

private theorem ok_root_8_7_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix6611 = some suffix6644 := by decide +kernel

private theorem ok_root_8_7_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_8_7_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix6645 = some suffix6678 := by decide +kernel

private theorem ok_root_8_7_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix6678 = some suffix6711 := by decide +kernel

private theorem ok_root_8_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.l suffix5894 = some suffix6711 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.l suffix5895 = some suffix6711
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6287)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
            · exact ok_root_8_7_5_b30_b0
            · exact ok_root_8_7_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_8_7_5_b30_b2
            · exact ok_root_8_7_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6043)
            · exact ok_root_8_7_5_b30_b4
            · exact ok_root_8_7_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_7_5_b30_b6
            · exact ok_root_8_7_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6141)
            · exact ok_root_8_7_5_b30_b8
            · exact ok_root_8_7_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
            · exact ok_root_8_7_5_b30_b10
            · exact ok_root_8_7_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
            · exact ok_root_8_7_5_b30_b12
            · exact ok_root_8_7_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
            · exact ok_root_8_7_5_b30_b14
            · exact ok_root_8_7_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
            · exact ok_root_8_7_5_b30_b16
            · exact ok_root_8_7_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
            · exact ok_root_8_7_5_b30_b18
            · exact ok_root_8_7_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_8_7_5_b30_b20
            · exact ok_root_8_7_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
            · exact ok_root_8_7_5_b30_b22
            · exact ok_root_8_7_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6544)
            · exact ok_root_8_7_5_b30_b24
            · exact ok_root_8_7_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
            · exact ok_root_8_7_5_b30_b26
            · exact ok_root_8_7_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_8_7_5_b30_b28
            · exact ok_root_8_7_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
            · exact ok_root_8_7_5_b30_b30
            · exact ok_root_8_7_5_b30_b31

private theorem ok_root_8_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.r suffix6711 = some suffix6724 := by decide +kernel

private theorem ok_root_8_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_4 T2_7 T3_8 T4_7 T5_5 suffix4594 = some suffix6724 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_7 T5_5 suffix4595 = some suffix6724
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4709)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5622)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6711)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix6724 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix370 = some suffix6725 := by
  have h12 : allH [] run_root_8_7 suffix6725 = some suffix6725 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_7 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix6725 = some suffix6725 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix6725 = some suffix6726 := by decide +kernel

private theorem ok_root_8_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.l suffix6727 = some suffix6728 := by decide +kernel

private theorem ok_root_8_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.r suffix6728 = some suffix6736 := by decide +kernel

private theorem ok_root_8_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.l suffix6736 = some suffix6736 := by decide +kernel

private theorem ok_root_8_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.r suffix6736 = some suffix6736 := by decide +kernel

private theorem ok_root_8_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.l suffix6736 = some suffix6737 := by decide +kernel

private theorem ok_root_8_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.r suffix6737 = some suffix6754 := by decide +kernel

private theorem ok_root_8_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.l suffix6754 = some suffix6754 := by decide +kernel

private theorem ok_root_8_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.r suffix6754 = some suffix6755 := by decide +kernel

private theorem ok_root_8_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.l suffix6755 = some suffix6755 := by decide +kernel

private theorem ok_root_8_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.r suffix6755 = some suffix6758 := by decide +kernel

private theorem ok_root_8_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.l suffix6758 = some suffix6758 := by decide +kernel

private theorem ok_root_8_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.r suffix6758 = some suffix6758 := by decide +kernel

private theorem ok_root_8_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.l suffix6758 = some suffix6759 := by decide +kernel

private theorem ok_root_8_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.r suffix6759 = some suffix6775 := by decide +kernel

private theorem ok_root_8_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.l suffix6775 = some suffix6775 := by decide +kernel

private theorem ok_root_8_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.r suffix6775 = some suffix6776 := by decide +kernel

private theorem ok_root_8_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.l suffix6776 = some suffix6777 := by decide +kernel

private theorem ok_root_8_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.r suffix6777 = some suffix6790 := by decide +kernel

private theorem ok_root_8_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.l suffix6790 = some suffix6790 := by decide +kernel

private theorem ok_root_8_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.r suffix6790 = some suffix6791 := by decide +kernel

private theorem ok_root_8_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.l suffix6791 = some suffix6792 := by decide +kernel

private theorem ok_root_8_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.r suffix6792 = some suffix6907 := by decide +kernel

private theorem ok_root_8_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.l suffix6907 = some suffix6907 := by decide +kernel

private theorem ok_root_8_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.r suffix6907 = some suffix6908 := by decide +kernel

private theorem ok_root_8_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.l suffix6908 = some suffix6909 := by decide +kernel

private theorem ok_root_8_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.r suffix6909 = some suffix6922 := by decide +kernel

private theorem ok_root_8_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.l suffix6922 = some suffix6922 := by decide +kernel

private theorem ok_root_8_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.r suffix6922 = some suffix6922 := by decide +kernel

private theorem ok_root_8_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.l suffix6922 = some suffix6923 := by decide +kernel

private theorem ok_root_8_8_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l suffix6924 = some suffix6925 := by decide +kernel

private theorem ok_root_8_8_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r suffix6925 = some suffix6958 := by decide +kernel

private theorem ok_root_8_8_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_8_8_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r suffix6959 = some suffix6960 := by decide +kernel

private theorem ok_root_8_8_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l suffix6960 = some suffix6961 := by decide +kernel

private theorem ok_root_8_8_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r suffix6961 = some suffix6994 := by decide +kernel

private theorem ok_root_8_8_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l suffix6994 = some suffix6995 := by decide +kernel

private theorem ok_root_8_8_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r suffix6995 = some suffix6996 := by decide +kernel

private theorem ok_root_8_8_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l suffix6996 = some suffix6997 := by decide +kernel

private theorem ok_root_8_8_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r suffix6997 = some suffix7028 := by decide +kernel

private theorem ok_root_8_8_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l suffix7028 = some suffix7028 := by decide +kernel

private theorem ok_root_8_8_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r suffix7028 = some suffix7029 := by decide +kernel

private theorem ok_root_8_8_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_8_8_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r suffix7030 = some suffix7063 := by decide +kernel

private theorem ok_root_8_8_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l suffix7063 = some suffix7064 := by decide +kernel

private theorem ok_root_8_8_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r suffix7064 = some suffix7065 := by decide +kernel

private theorem ok_root_8_8_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.l suffix7065 = some suffix7066 := by decide +kernel

private theorem ok_root_8_8_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_4.r.r suffix7066 = some suffix7099 := by decide +kernel

private theorem ok_root_8_8_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.l suffix7099 = some suffix7100 := by decide +kernel

private theorem ok_root_8_8_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_4.r.r suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_8_8_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.l suffix7101 = some suffix7102 := by decide +kernel

private theorem ok_root_8_8_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_4.r.r suffix7102 = some suffix7135 := by decide +kernel

private theorem ok_root_8_8_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.l suffix7135 = some suffix7136 := by decide +kernel

private theorem ok_root_8_8_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_4.r.r suffix7136 = some suffix7165 := by decide +kernel

private theorem ok_root_8_8_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.l suffix7165 = some suffix7166 := by decide +kernel

private theorem ok_root_8_8_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_4.r.r suffix7166 = some suffix7199 := by decide +kernel

private theorem ok_root_8_8_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.l suffix7199 = some suffix7200 := by decide +kernel

private theorem ok_root_8_8_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_4.r.r suffix7200 = some suffix7201 := by decide +kernel

private theorem ok_root_8_8_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.l suffix7201 = some suffix7202 := by decide +kernel

private theorem ok_root_8_8_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_4.r.r suffix7202 = some suffix7235 := by decide +kernel

private theorem ok_root_8_8_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.l suffix7235 = some suffix7236 := by decide +kernel

private theorem ok_root_8_8_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_4.r.r suffix7236 = some suffix7269 := by decide +kernel

private theorem ok_root_8_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.r suffix6923 = some suffix7269 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_8.l T5_4.r suffix6924 = some suffix7269
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_8_8_4_b29_b0
            · exact ok_root_8_8_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_8_8_4_b29_b2
            · exact ok_root_8_8_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
            · exact ok_root_8_8_4_b29_b4
            · exact ok_root_8_8_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_8_8_4_b29_b6
            · exact ok_root_8_8_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_8_8_4_b29_b8
            · exact ok_root_8_8_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7028)
            · exact ok_root_8_8_4_b29_b10
            · exact ok_root_8_8_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_8_8_4_b29_b12
            · exact ok_root_8_8_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7064)
            · exact ok_root_8_8_4_b29_b14
            · exact ok_root_8_8_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7165)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_8_8_4_b29_b16
            · exact ok_root_8_8_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
            · exact ok_root_8_8_4_b29_b18
            · exact ok_root_8_8_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7102)
            · exact ok_root_8_8_4_b29_b20
            · exact ok_root_8_8_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
            · exact ok_root_8_8_4_b29_b22
            · exact ok_root_8_8_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7166)
            · exact ok_root_8_8_4_b29_b24
            · exact ok_root_8_8_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_8_8_4_b29_b26
            · exact ok_root_8_8_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_8_8_4_b29_b28
            · exact ok_root_8_8_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
            · exact ok_root_8_8_4_b29_b30
            · exact ok_root_8_8_4_b29_b31

private theorem ok_root_8_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.l suffix7269 = some suffix7269 := by decide +kernel

private theorem ok_root_8_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_4.r suffix7269 = some suffix7274 := by decide +kernel

private theorem ok_root_8_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add T5_4.v) T1_4 T2_7 T3_8 T4_8 T5_4 suffix6726 = some suffix7274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_8 T5_4 suffix6727 = some suffix7274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6728)
            · exact ok_root_8_8_4_b0
            · exact ok_root_8_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
            · exact ok_root_8_8_4_b2
            · exact ok_root_8_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
            · exact ok_root_8_8_4_b4
            · exact ok_root_8_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_8_8_4_b6
            · exact ok_root_8_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
            · exact ok_root_8_8_4_b8
            · exact ok_root_8_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
            · exact ok_root_8_8_4_b10
            · exact ok_root_8_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
            · exact ok_root_8_8_4_b12
            · exact ok_root_8_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
            · exact ok_root_8_8_4_b14
            · exact ok_root_8_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
            · exact ok_root_8_8_4_b16
            · exact ok_root_8_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6790)
            · exact ok_root_8_8_4_b18
            · exact ok_root_8_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6792)
            · exact ok_root_8_8_4_b20
            · exact ok_root_8_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
            · exact ok_root_8_8_4_b22
            · exact ok_root_8_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_8_8_4_b24
            · exact ok_root_8_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
            · exact ok_root_8_8_4_b26
            · exact ok_root_8_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6923)
            · exact ok_root_8_8_4_b28
            · exact ok_root_8_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_8_8_4_b30
            · exact ok_root_8_8_4_b31

private theorem ok_root_8_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.l suffix7275 = some suffix7295 := by decide +kernel

private theorem ok_root_8_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_5.r suffix7295 = some suffix7296 := by decide +kernel

private theorem ok_root_8_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.l suffix7296 = some suffix7297 := by decide +kernel

private theorem ok_root_8_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_5.r suffix7297 = some suffix7297 := by decide +kernel

private theorem ok_root_8_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.l suffix7297 = some suffix7419 := by decide +kernel

private theorem ok_root_8_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_5.r suffix7419 = some suffix7423 := by decide +kernel

private theorem ok_root_8_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.l suffix7423 = some suffix7426 := by decide +kernel

private theorem ok_root_8_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_5.r suffix7426 = some suffix7427 := by decide +kernel

private theorem ok_root_8_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.l suffix7427 = some suffix7429 := by decide +kernel

private theorem ok_root_8_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_5.r suffix7429 = some suffix7429 := by decide +kernel

private theorem ok_root_8_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.l suffix7429 = some suffix7429 := by decide +kernel

private theorem ok_root_8_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_5.r suffix7429 = some suffix7429 := by decide +kernel

private theorem ok_root_8_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.l suffix7429 = some suffix7571 := by decide +kernel

private theorem ok_root_8_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_5.r suffix7571 = some suffix7577 := by decide +kernel

private theorem ok_root_8_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.l suffix7577 = some suffix7582 := by decide +kernel

private theorem ok_root_8_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_5.r suffix7582 = some suffix7584 := by decide +kernel

private theorem ok_root_8_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.l suffix7584 = some suffix7632 := by decide +kernel

private theorem ok_root_8_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_5.r suffix7632 = some suffix7633 := by decide +kernel

private theorem ok_root_8_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.l suffix7633 = some suffix7634 := by decide +kernel

private theorem ok_root_8_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_5.r suffix7634 = some suffix7634 := by decide +kernel

private theorem ok_root_8_8_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.l suffix7635 = some suffix7636 := by decide +kernel

private theorem ok_root_8_8_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.r suffix7636 = some suffix7637 := by decide +kernel

private theorem ok_root_8_8_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.l suffix7637 = some suffix7638 := by decide +kernel

private theorem ok_root_8_8_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.r suffix7638 = some suffix7639 := by decide +kernel

private theorem ok_root_8_8_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.l suffix7639 = some suffix7640 := by decide +kernel

private theorem ok_root_8_8_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.r suffix7640 = some suffix7641 := by decide +kernel

private theorem ok_root_8_8_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.l suffix7641 = some suffix7642 := by decide +kernel

private theorem ok_root_8_8_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.r suffix7642 = some suffix7643 := by decide +kernel

private theorem ok_root_8_8_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.l suffix7643 = some suffix7676 := by decide +kernel

private theorem ok_root_8_8_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.r suffix7676 = some suffix7705 := by decide +kernel

private theorem ok_root_8_8_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.r T5_5.l.l suffix7705 = some suffix7722 := by decide +kernel

private theorem ok_root_8_8_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.l T4_8.l.r T5_5.l.r suffix7722 = some suffix7732 := by decide +kernel

private theorem ok_root_8_8_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_8.l.l T5_5.l.l suffix7732 = some suffix7765 := by decide +kernel

private theorem ok_root_8_8_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_8.l.l T5_5.l.r suffix7765 = some suffix7792 := by decide +kernel

private theorem ok_root_8_8_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_8.l.r T5_5.l.l suffix7792 = some suffix7817 := by decide +kernel

private theorem ok_root_8_8_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.l.r T3_8.r.r T4_8.l.r T5_5.l.r suffix7817 = some suffix7836 := by decide +kernel

private theorem ok_root_8_8_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.l suffix7836 = some suffix7837 := by decide +kernel

private theorem ok_root_8_8_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_8.l.l T5_5.l.r suffix7837 = some suffix7838 := by decide +kernel

private theorem ok_root_8_8_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.l suffix7838 = some suffix7839 := by decide +kernel

private theorem ok_root_8_8_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.l T4_8.l.r T5_5.l.r suffix7839 = some suffix7839 := by decide +kernel

private theorem ok_root_8_8_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.l suffix7839 = some suffix7840 := by decide +kernel

private theorem ok_root_8_8_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_8.l.l T5_5.l.r suffix7840 = some suffix7841 := by decide +kernel

private theorem ok_root_8_8_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.l suffix7841 = some suffix7842 := by decide +kernel

private theorem ok_root_8_8_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.l T3_8.r.r T4_8.l.r T5_5.l.r suffix7842 = some suffix7842 := by decide +kernel

private theorem ok_root_8_8_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.l suffix7842 = some suffix7875 := by decide +kernel

private theorem ok_root_8_8_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_8.l.l T5_5.l.r suffix7875 = some suffix7899 := by decide +kernel

private theorem ok_root_8_8_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_8.l.r T5_5.l.l suffix7899 = some suffix7900 := by decide +kernel

private theorem ok_root_8_8_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.l T4_8.l.r T5_5.l.r suffix7900 = some suffix7905 := by decide +kernel

private theorem ok_root_8_8_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_8.l.l T5_5.l.l suffix7905 = some suffix7938 := by decide +kernel

private theorem ok_root_8_8_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_8.l.l T5_5.l.r suffix7938 = some suffix7961 := by decide +kernel

private theorem ok_root_8_8_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_8.l.r T5_5.l.l suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_8_8_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.l.r T3_8.r.r T4_8.l.r T5_5.l.r suffix7962 = some suffix7976 := by decide +kernel

private theorem ok_root_8_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_5.l suffix7634 = some suffix7976 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.r T4_8.l T5_5.l suffix7635 = some suffix7976
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7636)
            · exact ok_root_8_8_5_b20_b0
            · exact ok_root_8_8_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7638)
            · exact ok_root_8_8_5_b20_b2
            · exact ok_root_8_8_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
            · exact ok_root_8_8_5_b20_b4
            · exact ok_root_8_8_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7642)
            · exact ok_root_8_8_5_b20_b6
            · exact ok_root_8_8_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
            · exact ok_root_8_8_5_b20_b8
            · exact ok_root_8_8_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
            · exact ok_root_8_8_5_b20_b10
            · exact ok_root_8_8_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
            · exact ok_root_8_8_5_b20_b12
            · exact ok_root_8_8_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
            · exact ok_root_8_8_5_b20_b14
            · exact ok_root_8_8_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
            · exact ok_root_8_8_5_b20_b16
            · exact ok_root_8_8_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
            · exact ok_root_8_8_5_b20_b18
            · exact ok_root_8_8_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
            · exact ok_root_8_8_5_b20_b20
            · exact ok_root_8_8_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_8_8_5_b20_b22
            · exact ok_root_8_8_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
            · exact ok_root_8_8_5_b20_b24
            · exact ok_root_8_8_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_8_8_5_b20_b26
            · exact ok_root_8_8_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7938)
            · exact ok_root_8_8_5_b20_b28
            · exact ok_root_8_8_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_8_8_5_b20_b30
            · exact ok_root_8_8_5_b20_b31

private theorem ok_root_8_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_5.r suffix7976 = some suffix7985 := by decide +kernel

private theorem ok_root_8_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_5.l suffix7985 = some suffix7994 := by decide +kernel

private theorem ok_root_8_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_5.r suffix7994 = some suffix7997 := by decide +kernel

private theorem ok_root_8_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_5.l suffix7997 = some suffix8040 := by decide +kernel

private theorem ok_root_8_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_5.r suffix8040 = some suffix8044 := by decide +kernel

private theorem ok_root_8_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_5.l suffix8044 = some suffix8045 := by decide +kernel

private theorem ok_root_8_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_5.r suffix8045 = some suffix8045 := by decide +kernel

private theorem ok_root_8_8_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.l suffix8046 = some suffix8079 := by decide +kernel

private theorem ok_root_8_8_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.r suffix8079 = some suffix8110 := by decide +kernel

private theorem ok_root_8_8_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.l suffix8110 = some suffix8135 := by decide +kernel

private theorem ok_root_8_8_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.r suffix8135 = some suffix8152 := by decide +kernel

private theorem ok_root_8_8_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.l suffix8152 = some suffix8185 := by decide +kernel

private theorem ok_root_8_8_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.r suffix8185 = some suffix8218 := by decide +kernel

private theorem ok_root_8_8_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.l suffix8218 = some suffix8251 := by decide +kernel

private theorem ok_root_8_8_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.r suffix8251 = some suffix8284 := by decide +kernel

private theorem ok_root_8_8_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.l suffix8284 = some suffix8313 := by decide +kernel

private theorem ok_root_8_8_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.r suffix8313 = some suffix8324 := by decide +kernel

private theorem ok_root_8_8_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.l suffix8324 = some suffix8325 := by decide +kernel

private theorem ok_root_8_8_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.r suffix8325 = some suffix8330 := by decide +kernel

private theorem ok_root_8_8_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.l suffix8330 = some suffix8363 := by decide +kernel

private theorem ok_root_8_8_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.r suffix8363 = some suffix8394 := by decide +kernel

private theorem ok_root_8_8_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.l suffix8394 = some suffix8427 := by decide +kernel

private theorem ok_root_8_8_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.r suffix8427 = some suffix8456 := by decide +kernel

private theorem ok_root_8_8_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.l suffix8456 = some suffix8489 := by decide +kernel

private theorem ok_root_8_8_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.l T5_5.l.r suffix8489 = some suffix8522 := by decide +kernel

private theorem ok_root_8_8_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.l suffix8522 = some suffix8547 := by decide +kernel

private theorem ok_root_8_8_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_8.l.r T5_5.l.r suffix8547 = some suffix8570 := by decide +kernel

private theorem ok_root_8_8_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.l suffix8570 = some suffix8603 := by decide +kernel

private theorem ok_root_8_8_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.l T5_5.l.r suffix8603 = some suffix8636 := by decide +kernel

private theorem ok_root_8_8_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.l suffix8636 = some suffix8669 := by decide +kernel

private theorem ok_root_8_8_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_8.l.r T5_5.l.r suffix8669 = some suffix8702 := by decide +kernel

private theorem ok_root_8_8_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.l suffix8702 = some suffix8735 := by decide +kernel

private theorem ok_root_8_8_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.l T5_5.l.r suffix8735 = some suffix8766 := by decide +kernel

private theorem ok_root_8_8_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.l suffix8766 = some suffix8791 := by decide +kernel

private theorem ok_root_8_8_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_8.l.r T5_5.l.r suffix8791 = some suffix8812 := by decide +kernel

private theorem ok_root_8_8_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.l suffix8812 = some suffix8845 := by decide +kernel

private theorem ok_root_8_8_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.l T5_5.l.r suffix8845 = some suffix8878 := by decide +kernel

private theorem ok_root_8_8_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.l suffix8878 = some suffix8911 := by decide +kernel

private theorem ok_root_8_8_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_8.l.r T5_5.l.r suffix8911 = some suffix8944 := by decide +kernel

private theorem ok_root_8_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_5.l suffix8045 = some suffix8944 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_8.l T5_5.l suffix8046 = some suffix8944
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8456)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
            · exact ok_root_8_8_5_b28_b0
            · exact ok_root_8_8_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_8_8_5_b28_b2
            · exact ok_root_8_8_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8185)
            · exact ok_root_8_8_5_b28_b4
            · exact ok_root_8_8_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
            · exact ok_root_8_8_5_b28_b6
            · exact ok_root_8_8_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
            · exact ok_root_8_8_5_b28_b8
            · exact ok_root_8_8_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8325)
            · exact ok_root_8_8_5_b28_b10
            · exact ok_root_8_8_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
            · exact ok_root_8_8_5_b28_b12
            · exact ok_root_8_8_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8427)
            · exact ok_root_8_8_5_b28_b14
            · exact ok_root_8_8_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8489)
            · exact ok_root_8_8_5_b28_b16
            · exact ok_root_8_8_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
            · exact ok_root_8_8_5_b28_b18
            · exact ok_root_8_8_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8603)
            · exact ok_root_8_8_5_b28_b20
            · exact ok_root_8_8_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8669)
            · exact ok_root_8_8_5_b28_b22
            · exact ok_root_8_8_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8735)
            · exact ok_root_8_8_5_b28_b24
            · exact ok_root_8_8_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8791)
            · exact ok_root_8_8_5_b28_b26
            · exact ok_root_8_8_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8845)
            · exact ok_root_8_8_5_b28_b28
            · exact ok_root_8_8_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
            · exact ok_root_8_8_5_b28_b30
            · exact ok_root_8_8_5_b28_b31

private theorem ok_root_8_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_8.l T5_5.r suffix8944 = some suffix9094 := by decide +kernel

private theorem ok_root_8_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.l suffix9094 = some suffix9218 := by decide +kernel

private theorem ok_root_8_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_8.r T5_5.r suffix9218 = some suffix9231 := by decide +kernel

private theorem ok_root_8_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add T5_5.v) T1_4 T2_7 T3_8 T4_8 T5_5 suffix7274 = some suffix9231 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_8 T5_5 suffix7275 = some suffix9231
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7584)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
            · exact ok_root_8_8_5_b0
            · exact ok_root_8_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_8_8_5_b2
            · exact ok_root_8_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
            · exact ok_root_8_8_5_b4
            · exact ok_root_8_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
            · exact ok_root_8_8_5_b6
            · exact ok_root_8_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_8_5_b8
            · exact ok_root_8_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_8_5_b10
            · exact ok_root_8_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_8_8_5_b12
            · exact ok_root_8_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7582)
            · exact ok_root_8_8_5_b14
            · exact ok_root_8_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_8_8_5_b16
            · exact ok_root_8_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7634)
            · exact ok_root_8_8_5_b18
            · exact ok_root_8_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7976)
            · exact ok_root_8_8_5_b20
            · exact ok_root_8_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
            · exact ok_root_8_8_5_b22
            · exact ok_root_8_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8040)
            · exact ok_root_8_8_5_b24
            · exact ok_root_8_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
            · exact ok_root_8_8_5_b26
            · exact ok_root_8_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
            · exact ok_root_8_8_5_b28
            · exact ok_root_8_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_8_8_5_b30
            · exact ok_root_8_8_5_b31

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix9231 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix9234 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix9234 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix9234 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix9234 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix9234 = some suffix9234 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix6725 = some suffix9234 := by
  have h12 : allH [] run_root_8_8 suffix9234 = some suffix9234 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix9234 = some suffix9238 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix285 = some suffix9238 := by
  have h12 : allH [] run_root_8 suffix9238 = some suffix9238 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add v.v) T1_4 T2_7 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix9238 = some suffix9238 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix9238 = some suffix9241 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add v.v) T1_4 T2_7 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix9241 = some suffix9241 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix9241 = some suffix9241 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix9241 = some suffix9241 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix9241 = some suffix9244 := by decide +kernel

private theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.l suffix9245 = some suffix9246 := by decide +kernel

private theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_4.r suffix9246 = some suffix9247 := by decide +kernel

private theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.l suffix9247 = some suffix9248 := by decide +kernel

private theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_4.r suffix9248 = some suffix9249 := by decide +kernel

private theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.l suffix9249 = some suffix9249 := by decide +kernel

private theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_4.r suffix9249 = some suffix9249 := by decide +kernel

private theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.l suffix9249 = some suffix9249 := by decide +kernel

private theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_4.r suffix9249 = some suffix9249 := by decide +kernel

private theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.l suffix9249 = some suffix9250 := by decide +kernel

private theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_4.r suffix9250 = some suffix9251 := by decide +kernel

private theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.l suffix9251 = some suffix9252 := by decide +kernel

private theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_4.r suffix9252 = some suffix9266 := by decide +kernel

private theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.l suffix9266 = some suffix9266 := by decide +kernel

private theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_4.r suffix9266 = some suffix9266 := by decide +kernel

private theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.l suffix9266 = some suffix9266 := by decide +kernel

private theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_4.r suffix9266 = some suffix9267 := by decide +kernel

private theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.l suffix9267 = some suffix9268 := by decide +kernel

private theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_4.r suffix9268 = some suffix9269 := by decide +kernel

private theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.l suffix9269 = some suffix9270 := by decide +kernel

private theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_4.r suffix9270 = some suffix9281 := by decide +kernel

private theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.l suffix9281 = some suffix9281 := by decide +kernel

private theorem ok_root_9_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_4.r suffix9281 = some suffix9281 := by decide +kernel

private theorem ok_root_9_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.l suffix9281 = some suffix9281 := by decide +kernel

private theorem ok_root_9_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_4.r suffix9281 = some suffix9281 := by decide +kernel

private theorem ok_root_9_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.l suffix9281 = some suffix9282 := by decide +kernel

private theorem ok_root_9_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_4.r suffix9282 = some suffix9293 := by decide +kernel

private theorem ok_root_9_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.l suffix9293 = some suffix9307 := by decide +kernel

private theorem ok_root_9_7_4_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix9308 = some suffix9309 := by decide +kernel

private theorem ok_root_9_7_4_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix9309 = some suffix9310 := by decide +kernel

private theorem ok_root_9_7_4_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix9310 = some suffix9311 := by decide +kernel

private theorem ok_root_9_7_4_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix9311 = some suffix9344 := by decide +kernel

private theorem ok_root_9_7_4_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix9344 = some suffix9345 := by decide +kernel

private theorem ok_root_9_7_4_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix9345 = some suffix9346 := by decide +kernel

private theorem ok_root_9_7_4_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix9346 = some suffix9347 := by decide +kernel

private theorem ok_root_9_7_4_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix9347 = some suffix9348 := by decide +kernel

private theorem ok_root_9_7_4_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix9348 = some suffix9349 := by decide +kernel

private theorem ok_root_9_7_4_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix9349 = some suffix9350 := by decide +kernel

private theorem ok_root_9_7_4_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix9350 = some suffix9351 := by decide +kernel

private theorem ok_root_9_7_4_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix9351 = some suffix9384 := by decide +kernel

private theorem ok_root_9_7_4_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix9384 = some suffix9385 := by decide +kernel

private theorem ok_root_9_7_4_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix9385 = some suffix9386 := by decide +kernel

private theorem ok_root_9_7_4_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix9386 = some suffix9387 := by decide +kernel

private theorem ok_root_9_7_4_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix9387 = some suffix9388 := by decide +kernel

private theorem ok_root_9_7_4_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix9388 = some suffix9389 := by decide +kernel

private theorem ok_root_9_7_4_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix9389 = some suffix9390 := by decide +kernel

private theorem ok_root_9_7_4_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix9390 = some suffix9391 := by decide +kernel

private theorem ok_root_9_7_4_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix9391 = some suffix9424 := by decide +kernel

private theorem ok_root_9_7_4_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix9424 = some suffix9425 := by decide +kernel

private theorem ok_root_9_7_4_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix9425 = some suffix9426 := by decide +kernel

private theorem ok_root_9_7_4_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix9426 = some suffix9427 := by decide +kernel

private theorem ok_root_9_7_4_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix9427 = some suffix9428 := by decide +kernel

private theorem ok_root_9_7_4_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix9428 = some suffix9461 := by decide +kernel

private theorem ok_root_9_7_4_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix9461 = some suffix9494 := by decide +kernel

private theorem ok_root_9_7_4_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix9494 = some suffix9527 := by decide +kernel

private theorem ok_root_9_7_4_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix9527 = some suffix9560 := by decide +kernel

private theorem ok_root_9_7_4_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix9560 = some suffix9561 := by decide +kernel

private theorem ok_root_9_7_4_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix9561 = some suffix9562 := by decide +kernel

private theorem ok_root_9_7_4_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix9562 = some suffix9563 := by decide +kernel

private theorem ok_root_9_7_4_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix9563 = some suffix9596 := by decide +kernel

private theorem ok_root_9_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.r suffix9307 = some suffix9596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_7.r T5_4.r suffix9308 = some suffix9596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
            · exact ok_root_9_7_4_b27_b0
            · exact ok_root_9_7_4_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_9_7_4_b27_b2
            · exact ok_root_9_7_4_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9345)
            · exact ok_root_9_7_4_b27_b4
            · exact ok_root_9_7_4_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
            · exact ok_root_9_7_4_b27_b6
            · exact ok_root_9_7_4_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
            · exact ok_root_9_7_4_b27_b8
            · exact ok_root_9_7_4_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_9_7_4_b27_b10
            · exact ok_root_9_7_4_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9385)
            · exact ok_root_9_7_4_b27_b12
            · exact ok_root_9_7_4_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9387)
            · exact ok_root_9_7_4_b27_b14
            · exact ok_root_9_7_4_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
            · exact ok_root_9_7_4_b27_b16
            · exact ok_root_9_7_4_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9391)
            · exact ok_root_9_7_4_b27_b18
            · exact ok_root_9_7_4_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9425)
            · exact ok_root_9_7_4_b27_b20
            · exact ok_root_9_7_4_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9427)
            · exact ok_root_9_7_4_b27_b22
            · exact ok_root_9_7_4_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
            · exact ok_root_9_7_4_b27_b24
            · exact ok_root_9_7_4_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9527)
            · exact ok_root_9_7_4_b27_b26
            · exact ok_root_9_7_4_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9561)
            · exact ok_root_9_7_4_b27_b28
            · exact ok_root_9_7_4_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9563)
            · exact ok_root_9_7_4_b27_b30
            · exact ok_root_9_7_4_b27_b31

private theorem ok_root_9_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.l suffix9596 = some suffix9596 := by decide +kernel

private theorem ok_root_9_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.r suffix9596 = some suffix9596 := by decide +kernel

private theorem ok_root_9_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.l suffix9596 = some suffix9597 := by decide +kernel

private theorem ok_root_9_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.r suffix9597 = some suffix9598 := by decide +kernel

private theorem ok_root_9_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add T5_4.v) T1_4 T2_7 T3_9 T4_7 T5_4 suffix9244 = some suffix9598 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_7 T5_4 suffix9245 = some suffix9598
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9267)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9246)
            · exact ok_root_9_7_4_b0
            · exact ok_root_9_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9248)
            · exact ok_root_9_7_4_b2
            · exact ok_root_9_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_9_7_4_b4
            · exact ok_root_9_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_9_7_4_b6
            · exact ok_root_9_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_9_7_4_b8
            · exact ok_root_9_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_9_7_4_b10
            · exact ok_root_9_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_9_7_4_b12
            · exact ok_root_9_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_9_7_4_b14
            · exact ok_root_9_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9268)
            · exact ok_root_9_7_4_b16
            · exact ok_root_9_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9270)
            · exact ok_root_9_7_4_b18
            · exact ok_root_9_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_9_7_4_b20
            · exact ok_root_9_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_9_7_4_b22
            · exact ok_root_9_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
            · exact ok_root_9_7_4_b24
            · exact ok_root_9_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
            · exact ok_root_9_7_4_b26
            · exact ok_root_9_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
            · exact ok_root_9_7_4_b28
            · exact ok_root_9_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9597)
            · exact ok_root_9_7_4_b30
            · exact ok_root_9_7_4_b31

private theorem ok_root_9_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.l suffix9599 = some suffix9599 := by decide +kernel

private theorem ok_root_9_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.r suffix9599 = some suffix9599 := by decide +kernel

private theorem ok_root_9_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.l suffix9599 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.r suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.l suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.r suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.l suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.r suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.l suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.r suffix9604 = some suffix9604 := by decide +kernel

private theorem ok_root_9_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.l suffix9604 = some suffix9614 := by decide +kernel

private theorem ok_root_9_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.r suffix9614 = some suffix9615 := by decide +kernel

private theorem ok_root_9_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.l suffix9615 = some suffix9615 := by decide +kernel

private theorem ok_root_9_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.r suffix9615 = some suffix9615 := by decide +kernel

private theorem ok_root_9_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.l suffix9615 = some suffix9616 := by decide +kernel

private theorem ok_root_9_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.r suffix9616 = some suffix9616 := by decide +kernel

private theorem ok_root_9_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.l suffix9616 = some suffix9616 := by decide +kernel

private theorem ok_root_9_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.r suffix9616 = some suffix9616 := by decide +kernel

private theorem ok_root_9_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.l suffix9616 = some suffix9625 := by decide +kernel

private theorem ok_root_9_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.r suffix9625 = some suffix9626 := by decide +kernel

private theorem ok_root_9_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.l suffix9626 = some suffix9626 := by decide +kernel

private theorem ok_root_9_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.r suffix9626 = some suffix9626 := by decide +kernel

private theorem ok_root_9_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.l suffix9626 = some suffix9626 := by decide +kernel

private theorem ok_root_9_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.r suffix9626 = some suffix9626 := by decide +kernel

private theorem ok_root_9_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.l suffix9626 = some suffix9629 := by decide +kernel

private theorem ok_root_9_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.r suffix9629 = some suffix9629 := by decide +kernel

private theorem ok_root_9_7_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l suffix9630 = some suffix9631 := by decide +kernel

private theorem ok_root_9_7_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r suffix9631 = some suffix9632 := by decide +kernel

private theorem ok_root_9_7_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l suffix9632 = some suffix9665 := by decide +kernel

private theorem ok_root_9_7_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r suffix9665 = some suffix9685 := by decide +kernel

private theorem ok_root_9_7_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l suffix9685 = some suffix9686 := by decide +kernel

private theorem ok_root_9_7_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r suffix9686 = some suffix9686 := by decide +kernel

private theorem ok_root_9_7_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l suffix9686 = some suffix9687 := by decide +kernel

private theorem ok_root_9_7_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r suffix9687 = some suffix9688 := by decide +kernel

private theorem ok_root_9_7_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l suffix9688 = some suffix9689 := by decide +kernel

private theorem ok_root_9_7_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r suffix9689 = some suffix9690 := by decide +kernel

private theorem ok_root_9_7_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l suffix9690 = some suffix9723 := by decide +kernel

private theorem ok_root_9_7_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r suffix9723 = some suffix9746 := by decide +kernel

private theorem ok_root_9_7_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l suffix9746 = some suffix9747 := by decide +kernel

private theorem ok_root_9_7_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r suffix9747 = some suffix9747 := by decide +kernel

private theorem ok_root_9_7_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l suffix9747 = some suffix9748 := by decide +kernel

private theorem ok_root_9_7_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r suffix9748 = some suffix9749 := by decide +kernel

private theorem ok_root_9_7_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l suffix9749 = some suffix9750 := by decide +kernel

private theorem ok_root_9_7_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r suffix9750 = some suffix9751 := by decide +kernel

private theorem ok_root_9_7_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l suffix9751 = some suffix9784 := by decide +kernel

private theorem ok_root_9_7_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r suffix9784 = some suffix9807 := by decide +kernel

private theorem ok_root_9_7_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l suffix9807 = some suffix9808 := by decide +kernel

private theorem ok_root_9_7_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r suffix9808 = some suffix9808 := by decide +kernel

private theorem ok_root_9_7_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l suffix9808 = some suffix9809 := by decide +kernel

private theorem ok_root_9_7_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r suffix9809 = some suffix9810 := by decide +kernel

private theorem ok_root_9_7_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l suffix9810 = some suffix9811 := by decide +kernel

private theorem ok_root_9_7_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r suffix9811 = some suffix9812 := by decide +kernel

private theorem ok_root_9_7_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l suffix9812 = some suffix9845 := by decide +kernel

private theorem ok_root_9_7_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r suffix9845 = some suffix9878 := by decide +kernel

private theorem ok_root_9_7_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l suffix9878 = some suffix9879 := by decide +kernel

private theorem ok_root_9_7_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r suffix9879 = some suffix9879 := by decide +kernel

private theorem ok_root_9_7_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l suffix9879 = some suffix9910 := by decide +kernel

private theorem ok_root_9_7_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r suffix9910 = some suffix9911 := by decide +kernel

private theorem ok_root_9_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.l suffix9629 = some suffix9911 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.l suffix9630 = some suffix9911
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9631)
            · exact ok_root_9_7_5_b26_b0
            · exact ok_root_9_7_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9665)
            · exact ok_root_9_7_5_b26_b2
            · exact ok_root_9_7_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
            · exact ok_root_9_7_5_b26_b4
            · exact ok_root_9_7_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9687)
            · exact ok_root_9_7_5_b26_b6
            · exact ok_root_9_7_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9689)
            · exact ok_root_9_7_5_b26_b8
            · exact ok_root_9_7_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9723)
            · exact ok_root_9_7_5_b26_b10
            · exact ok_root_9_7_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_9_7_5_b26_b12
            · exact ok_root_9_7_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9748)
            · exact ok_root_9_7_5_b26_b14
            · exact ok_root_9_7_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9750)
            · exact ok_root_9_7_5_b26_b16
            · exact ok_root_9_7_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
            · exact ok_root_9_7_5_b26_b18
            · exact ok_root_9_7_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
            · exact ok_root_9_7_5_b26_b20
            · exact ok_root_9_7_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9809)
            · exact ok_root_9_7_5_b26_b22
            · exact ok_root_9_7_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9811)
            · exact ok_root_9_7_5_b26_b24
            · exact ok_root_9_7_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_9_7_5_b26_b26
            · exact ok_root_9_7_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
            · exact ok_root_9_7_5_b26_b28
            · exact ok_root_9_7_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
            · exact ok_root_9_7_5_b26_b30
            · exact ok_root_9_7_5_b26_b31

private theorem ok_root_9_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.r suffix9911 = some suffix9917 := by decide +kernel

private theorem ok_root_9_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.l suffix9917 = some suffix9917 := by decide +kernel

private theorem ok_root_9_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.r suffix9917 = some suffix9917 := by decide +kernel

private theorem ok_root_9_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.l suffix9917 = some suffix9921 := by decide +kernel

private theorem ok_root_9_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.r suffix9921 = some suffix9921 := by decide +kernel

private theorem ok_root_9_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add T5_5.v) T1_4 T2_7 T3_9 T4_7 T5_5 suffix9598 = some suffix9921 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_7 T5_5 suffix9599 = some suffix9921
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9599)
            · exact ok_root_9_7_5_b0
            · exact ok_root_9_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b2
            · exact ok_root_9_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b4
            · exact ok_root_9_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b6
            · exact ok_root_9_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b8
            · exact ok_root_9_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9614)
            · exact ok_root_9_7_5_b10
            · exact ok_root_9_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
            · exact ok_root_9_7_5_b12
            · exact ok_root_9_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_9_7_5_b14
            · exact ok_root_9_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_9_7_5_b16
            · exact ok_root_9_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9625)
            · exact ok_root_9_7_5_b18
            · exact ok_root_9_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
            · exact ok_root_9_7_5_b20
            · exact ok_root_9_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
            · exact ok_root_9_7_5_b22
            · exact ok_root_9_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
            · exact ok_root_9_7_5_b24
            · exact ok_root_9_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_9_7_5_b26
            · exact ok_root_9_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_9_7_5_b28
            · exact ok_root_9_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
            · exact ok_root_9_7_5_b30
            · exact ok_root_9_7_5_b31

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix9921 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix9241 = some suffix9922 := by
  have h12 : allH [] run_root_9_7 suffix9922 = some suffix9922 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

private noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_8.v).add v.v) T1_4 T2_7 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix9922 = some suffix9922 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix9922 = some suffix9923 := by decide +kernel

private theorem ok_root_9_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.l suffix9924 = some suffix9924 := by decide +kernel

private theorem ok_root_9_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_4.r suffix9924 = some suffix9925 := by decide +kernel

private theorem ok_root_9_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.l suffix9925 = some suffix9925 := by decide +kernel

private theorem ok_root_9_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_4.r suffix9925 = some suffix9926 := by decide +kernel

private theorem ok_root_9_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.l suffix9926 = some suffix9926 := by decide +kernel

private theorem ok_root_9_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_4.r suffix9926 = some suffix9926 := by decide +kernel

private theorem ok_root_9_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.l suffix9926 = some suffix9926 := by decide +kernel

private theorem ok_root_9_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_4.r suffix9926 = some suffix9926 := by decide +kernel

private theorem ok_root_9_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.l suffix9926 = some suffix9927 := by decide +kernel

private theorem ok_root_9_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_4.r suffix9927 = some suffix9942 := by decide +kernel

private theorem ok_root_9_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.l suffix9942 = some suffix9942 := by decide +kernel

private theorem ok_root_9_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_4.r suffix9942 = some suffix9943 := by decide +kernel

private theorem ok_root_9_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.l suffix9943 = some suffix9943 := by decide +kernel

private theorem ok_root_9_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_4.r suffix9943 = some suffix9944 := by decide +kernel

private theorem ok_root_9_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.l suffix9944 = some suffix9944 := by decide +kernel

private theorem ok_root_9_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_4.r suffix9944 = some suffix9945 := by decide +kernel

private theorem ok_root_9_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.l suffix9945 = some suffix9945 := by decide +kernel

private theorem ok_root_9_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_4.r suffix9945 = some suffix9955 := by decide +kernel

private theorem ok_root_9_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.l suffix9955 = some suffix9955 := by decide +kernel

private theorem ok_root_9_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_4.r suffix9955 = some suffix9956 := by decide +kernel

private theorem ok_root_9_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.l suffix9956 = some suffix9956 := by decide +kernel

private theorem ok_root_9_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_4.r suffix9956 = some suffix9957 := by decide +kernel

private theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.l suffix9957 = some suffix9957 := by decide +kernel

private theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_4.r suffix9957 = some suffix9957 := by decide +kernel

private theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.l suffix9957 = some suffix9958 := by decide +kernel

private theorem ok_root_9_8_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix9959 = some suffix9960 := by decide +kernel

private theorem ok_root_9_8_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix9960 = some suffix9993 := by decide +kernel

private theorem ok_root_9_8_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix9993 = some suffix9994 := by decide +kernel

private theorem ok_root_9_8_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix9994 = some suffix10019 := by decide +kernel

private theorem ok_root_9_8_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix10019 = some suffix10020 := by decide +kernel

private theorem ok_root_9_8_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix10020 = some suffix10021 := by decide +kernel

private theorem ok_root_9_8_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix10021 = some suffix10022 := by decide +kernel

private theorem ok_root_9_8_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix10022 = some suffix10023 := by decide +kernel

private theorem ok_root_9_8_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix10023 = some suffix10024 := by decide +kernel

private theorem ok_root_9_8_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix10024 = some suffix10057 := by decide +kernel

private theorem ok_root_9_8_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix10057 = some suffix10058 := by decide +kernel

private theorem ok_root_9_8_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix10058 = some suffix10090 := by decide +kernel

private theorem ok_root_9_8_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix10090 = some suffix10091 := by decide +kernel

private theorem ok_root_9_8_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix10091 = some suffix10092 := by decide +kernel

private theorem ok_root_9_8_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix10092 = some suffix10093 := by decide +kernel

private theorem ok_root_9_8_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix10093 = some suffix10094 := by decide +kernel

private theorem ok_root_9_8_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix10094 = some suffix10095 := by decide +kernel

private theorem ok_root_9_8_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix10095 = some suffix10128 := by decide +kernel

private theorem ok_root_9_8_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix10128 = some suffix10129 := by decide +kernel

private theorem ok_root_9_8_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix10129 = some suffix10158 := by decide +kernel

private theorem ok_root_9_8_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix10158 = some suffix10159 := by decide +kernel

private theorem ok_root_9_8_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix10159 = some suffix10160 := by decide +kernel

private theorem ok_root_9_8_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix10160 = some suffix10161 := by decide +kernel

private theorem ok_root_9_8_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix10161 = some suffix10162 := by decide +kernel

private theorem ok_root_9_8_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix10162 = some suffix10163 := by decide +kernel

private theorem ok_root_9_8_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix10163 = some suffix10196 := by decide +kernel

private theorem ok_root_9_8_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix10196 = some suffix10197 := by decide +kernel

private theorem ok_root_9_8_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix10197 = some suffix10230 := by decide +kernel

private theorem ok_root_9_8_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix10230 = some suffix10231 := by decide +kernel

private theorem ok_root_9_8_4_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix10231 = some suffix10264 := by decide +kernel

private theorem ok_root_9_8_4_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix10264 = some suffix10265 := by decide +kernel

private theorem ok_root_9_8_4_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix10265 = some suffix10297 := by decide +kernel

private theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.r suffix9958 = some suffix10297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_8.l T5_4.r suffix9959 = some suffix10297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10094)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10023)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9960)
            · exact ok_root_9_8_4_b25_b0
            · exact ok_root_9_8_4_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9994)
            · exact ok_root_9_8_4_b25_b2
            · exact ok_root_9_8_4_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
            · exact ok_root_9_8_4_b25_b4
            · exact ok_root_9_8_4_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10022)
            · exact ok_root_9_8_4_b25_b6
            · exact ok_root_9_8_4_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10024)
            · exact ok_root_9_8_4_b25_b8
            · exact ok_root_9_8_4_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10058)
            · exact ok_root_9_8_4_b25_b10
            · exact ok_root_9_8_4_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10091)
            · exact ok_root_9_8_4_b25_b12
            · exact ok_root_9_8_4_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_9_8_4_b25_b14
            · exact ok_root_9_8_4_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10095)
            · exact ok_root_9_8_4_b25_b16
            · exact ok_root_9_8_4_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
            · exact ok_root_9_8_4_b25_b18
            · exact ok_root_9_8_4_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10159)
            · exact ok_root_9_8_4_b25_b20
            · exact ok_root_9_8_4_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10161)
            · exact ok_root_9_8_4_b25_b22
            · exact ok_root_9_8_4_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
            · exact ok_root_9_8_4_b25_b24
            · exact ok_root_9_8_4_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
            · exact ok_root_9_8_4_b25_b26
            · exact ok_root_9_8_4_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10231)
            · exact ok_root_9_8_4_b25_b28
            · exact ok_root_9_8_4_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
            · exact ok_root_9_8_4_b25_b30
            · exact ok_root_9_8_4_b25_b31

private theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.l suffix10297 = some suffix10297 := by decide +kernel

private theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_4.r suffix10297 = some suffix10307 := by decide +kernel

private theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.l suffix10307 = some suffix10308 := by decide +kernel

private theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_4.r suffix10308 = some suffix10319 := by decide +kernel

private theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.l suffix10319 = some suffix10319 := by decide +kernel

private theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_4.r suffix10319 = some suffix10322 := by decide +kernel

private theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_4 T2_7 T3_9 T4_8 T5_4 suffix9923 = some suffix10322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_8 T5_4 suffix9924 = some suffix10322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9945)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9924)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9925)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9926)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9927)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9944)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9945)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9957)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9958)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10297)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10319)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

private theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.l suffix10323 = some suffix10334 := by decide +kernel

private theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.l T5_5.r suffix10334 = some suffix10336 := by decide +kernel

private theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.l suffix10336 = some suffix10339 := by decide +kernel

private theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_8.r T5_5.r suffix10339 = some suffix10340 := by decide +kernel

private theorem ok_root_9_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_5.l suffix10340 = some suffix10341 := by decide +kernel

private theorem ok_root_9_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_8.l T5_5.r suffix10341 = some suffix10341 := by decide +kernel

private theorem ok_root_9_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_5.l suffix10341 = some suffix10342 := by decide +kernel

private theorem ok_root_9_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_8.r T5_5.r suffix10342 = some suffix10343 := by decide +kernel

private theorem ok_root_9_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_5.l suffix10343 = some suffix10378 := by decide +kernel

private theorem ok_root_9_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_8.l T5_5.r suffix10378 = some suffix10385 := by decide +kernel

private theorem ok_root_9_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_5.l suffix10385 = some suffix10394 := by decide +kernel

private theorem ok_root_9_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_8.r T5_5.r suffix10394 = some suffix10399 := by decide +kernel

private theorem ok_root_9_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_5.l suffix10399 = some suffix10403 := by decide +kernel

private theorem ok_root_9_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_8.l T5_5.r suffix10403 = some suffix10404 := by decide +kernel

private theorem ok_root_9_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_5.l suffix10404 = some suffix10407 := by decide +kernel

private theorem ok_root_9_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_8.r T5_5.r suffix10407 = some suffix10408 := by decide +kernel

private theorem ok_root_9_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_5.l suffix10408 = some suffix10435 := by decide +kernel

private theorem ok_root_9_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_8.l T5_5.r suffix10435 = some suffix10440 := by decide +kernel

private theorem ok_root_9_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_5.l suffix10440 = some suffix10446 := by decide +kernel

private theorem ok_root_9_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_8.r T5_5.r suffix10446 = some suffix10449 := by decide +kernel

private theorem ok_root_9_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_5.l suffix10449 = some suffix10450 := by decide +kernel

private theorem ok_root_9_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_8.l T5_5.r suffix10450 = some suffix10450 := by decide +kernel

private theorem ok_root_9_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_5.l suffix10450 = some suffix10451 := by decide +kernel

private theorem ok_root_9_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_8.r T5_5.r suffix10451 = some suffix10452 := by decide +kernel

private theorem ok_root_9_8_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix10453 = some suffix10486 := by decide +kernel

private theorem ok_root_9_8_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix10486 = some suffix10518 := by decide +kernel

private theorem ok_root_9_8_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix10518 = some suffix10551 := by decide +kernel

private theorem ok_root_9_8_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix10551 = some suffix10584 := by decide +kernel

private theorem ok_root_9_8_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix10584 = some suffix10585 := by decide +kernel

private theorem ok_root_9_8_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix10585 = some suffix10586 := by decide +kernel

private theorem ok_root_9_8_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix10586 = some suffix10609 := by decide +kernel

private theorem ok_root_9_8_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix10609 = some suffix10630 := by decide +kernel

private theorem ok_root_9_8_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix10630 = some suffix10663 := by decide +kernel

private theorem ok_root_9_8_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix10663 = some suffix10696 := by decide +kernel

private theorem ok_root_9_8_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix10696 = some suffix10729 := by decide +kernel

private theorem ok_root_9_8_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix10729 = some suffix10762 := by decide +kernel

private theorem ok_root_9_8_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix10762 = some suffix10795 := by decide +kernel

private theorem ok_root_9_8_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix10795 = some suffix10816 := by decide +kernel

private theorem ok_root_9_8_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix10816 = some suffix10849 := by decide +kernel

private theorem ok_root_9_8_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix10849 = some suffix10880 := by decide +kernel

private theorem ok_root_9_8_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix10880 = some suffix10913 := by decide +kernel

private theorem ok_root_9_8_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix10913 = some suffix10946 := by decide +kernel

private theorem ok_root_9_8_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix10946 = some suffix10979 := by decide +kernel

private theorem ok_root_9_8_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix10979 = some suffix11012 := by decide +kernel

private theorem ok_root_9_8_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix11012 = some suffix11013 := by decide +kernel

private theorem ok_root_9_8_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix11013 = some suffix11014 := by decide +kernel

private theorem ok_root_9_8_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix11014 = some suffix11015 := by decide +kernel

private theorem ok_root_9_8_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix11015 = some suffix11038 := by decide +kernel

private theorem ok_root_9_8_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix11038 = some suffix11071 := by decide +kernel

private theorem ok_root_9_8_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix11071 = some suffix11104 := by decide +kernel

private theorem ok_root_9_8_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix11104 = some suffix11137 := by decide +kernel

private theorem ok_root_9_8_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix11137 = some suffix11170 := by decide +kernel

private theorem ok_root_9_8_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix11170 = some suffix11203 := by decide +kernel

private theorem ok_root_9_8_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix11203 = some suffix11234 := by decide +kernel

private theorem ok_root_9_8_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix11234 = some suffix11267 := by decide +kernel

private theorem ok_root_9_8_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix11267 = some suffix11300 := by decide +kernel

private theorem ok_root_9_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_5.l suffix10452 = some suffix11300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_8.l T5_5.l suffix10453 = some suffix11300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10880)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10630)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
            · exact ok_root_9_8_5_b24_b0
            · exact ok_root_9_8_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
            · exact ok_root_9_8_5_b24_b2
            · exact ok_root_9_8_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10585)
            · exact ok_root_9_8_5_b24_b4
            · exact ok_root_9_8_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_9_8_5_b24_b6
            · exact ok_root_9_8_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10663)
            · exact ok_root_9_8_5_b24_b8
            · exact ok_root_9_8_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10729)
            · exact ok_root_9_8_5_b24_b10
            · exact ok_root_9_8_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10795)
            · exact ok_root_9_8_5_b24_b12
            · exact ok_root_9_8_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10849)
            · exact ok_root_9_8_5_b24_b14
            · exact ok_root_9_8_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10913)
            · exact ok_root_9_8_5_b24_b16
            · exact ok_root_9_8_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10979)
            · exact ok_root_9_8_5_b24_b18
            · exact ok_root_9_8_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11013)
            · exact ok_root_9_8_5_b24_b20
            · exact ok_root_9_8_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11015)
            · exact ok_root_9_8_5_b24_b22
            · exact ok_root_9_8_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
            · exact ok_root_9_8_5_b24_b24
            · exact ok_root_9_8_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11137)
            · exact ok_root_9_8_5_b24_b26
            · exact ok_root_9_8_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11203)
            · exact ok_root_9_8_5_b24_b28
            · exact ok_root_9_8_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11267)
            · exact ok_root_9_8_5_b24_b30
            · exact ok_root_9_8_5_b24_b31

private theorem ok_root_9_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_8.l T5_5.r suffix11300 = some suffix11509 := by decide +kernel

private theorem ok_root_9_8_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.r.l T5_5.l.l suffix11510 = some suffix11524 := by decide +kernel

private theorem ok_root_9_8_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.r.l T5_5.l.r suffix11524 = some suffix11543 := by decide +kernel

private theorem ok_root_9_8_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.r.r T5_5.l.l suffix11543 = some suffix11543 := by decide +kernel

private theorem ok_root_9_8_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_8.r.r T5_5.l.r suffix11543 = some suffix11544 := by decide +kernel

private theorem ok_root_9_8_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.r.l T5_5.l.l suffix11544 = some suffix11549 := by decide +kernel

private theorem ok_root_9_8_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.r.l T5_5.l.r suffix11549 = some suffix11558 := by decide +kernel

private theorem ok_root_9_8_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.r.r T5_5.l.l suffix11558 = some suffix11558 := by decide +kernel

private theorem ok_root_9_8_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_8.r.r T5_5.l.r suffix11558 = some suffix11559 := by decide +kernel

private theorem ok_root_9_8_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.r.l T5_5.l.l suffix11559 = some suffix11582 := by decide +kernel

private theorem ok_root_9_8_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.r.l T5_5.l.r suffix11582 = some suffix11609 := by decide +kernel

private theorem ok_root_9_8_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.r.r T5_5.l.l suffix11609 = some suffix11610 := by decide +kernel

private theorem ok_root_9_8_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_8.r.r T5_5.l.r suffix11610 = some suffix11611 := by decide +kernel

private theorem ok_root_9_8_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.r.l T5_5.l.l suffix11611 = some suffix11633 := by decide +kernel

private theorem ok_root_9_8_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.r.l T5_5.l.r suffix11633 = some suffix11663 := by decide +kernel

private theorem ok_root_9_8_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.r.r T5_5.l.l suffix11663 = some suffix11664 := by decide +kernel

private theorem ok_root_9_8_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_8.r.r T5_5.l.r suffix11664 = some suffix11665 := by decide +kernel

private theorem ok_root_9_8_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.r.l T5_5.l.l suffix11665 = some suffix11684 := by decide +kernel

private theorem ok_root_9_8_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.r.l T5_5.l.r suffix11684 = some suffix11704 := by decide +kernel

private theorem ok_root_9_8_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.r.r T5_5.l.l suffix11704 = some suffix11705 := by decide +kernel

private theorem ok_root_9_8_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_8.r.r T5_5.l.r suffix11705 = some suffix11706 := by decide +kernel

private theorem ok_root_9_8_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.r.l T5_5.l.l suffix11706 = some suffix11707 := by decide +kernel

private theorem ok_root_9_8_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.r.l T5_5.l.r suffix11707 = some suffix11719 := by decide +kernel

private theorem ok_root_9_8_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.r.r T5_5.l.l suffix11719 = some suffix11719 := by decide +kernel

private theorem ok_root_9_8_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_8.r.r T5_5.l.r suffix11719 = some suffix11720 := by decide +kernel

private theorem ok_root_9_8_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.r.l T5_5.l.l suffix11720 = some suffix11753 := by decide +kernel

private theorem ok_root_9_8_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.r.l T5_5.l.r suffix11753 = some suffix11786 := by decide +kernel

private theorem ok_root_9_8_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.r.r T5_5.l.l suffix11786 = some suffix11787 := by decide +kernel

private theorem ok_root_9_8_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_8.r.r T5_5.l.r suffix11787 = some suffix11794 := by decide +kernel

private theorem ok_root_9_8_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.r.l T5_5.l.l suffix11794 = some suffix11825 := by decide +kernel

private theorem ok_root_9_8_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.r.l T5_5.l.r suffix11825 = some suffix11858 := by decide +kernel

private theorem ok_root_9_8_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.r.r T5_5.l.l suffix11858 = some suffix11859 := by decide +kernel

private theorem ok_root_9_8_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_8.r.r T5_5.l.r suffix11859 = some suffix11870 := by decide +kernel

private theorem ok_root_9_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_5.l suffix11509 = some suffix11870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_8.r T5_5.l suffix11510 = some suffix11870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
            · exact ok_root_9_8_5_b26_b0
            · exact ok_root_9_8_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11543)
            · exact ok_root_9_8_5_b26_b2
            · exact ok_root_9_8_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11549)
            · exact ok_root_9_8_5_b26_b4
            · exact ok_root_9_8_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11558)
            · exact ok_root_9_8_5_b26_b6
            · exact ok_root_9_8_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11582)
            · exact ok_root_9_8_5_b26_b8
            · exact ok_root_9_8_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11610)
            · exact ok_root_9_8_5_b26_b10
            · exact ok_root_9_8_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_9_8_5_b26_b12
            · exact ok_root_9_8_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
            · exact ok_root_9_8_5_b26_b14
            · exact ok_root_9_8_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11684)
            · exact ok_root_9_8_5_b26_b16
            · exact ok_root_9_8_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11705)
            · exact ok_root_9_8_5_b26_b18
            · exact ok_root_9_8_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11707)
            · exact ok_root_9_8_5_b26_b20
            · exact ok_root_9_8_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
            · exact ok_root_9_8_5_b26_b22
            · exact ok_root_9_8_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11753)
            · exact ok_root_9_8_5_b26_b24
            · exact ok_root_9_8_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11787)
            · exact ok_root_9_8_5_b26_b26
            · exact ok_root_9_8_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11825)
            · exact ok_root_9_8_5_b26_b28
            · exact ok_root_9_8_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11859)
            · exact ok_root_9_8_5_b26_b30
            · exact ok_root_9_8_5_b26_b31

private theorem ok_root_9_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_8.r T5_5.r suffix11870 = some suffix11988 := by decide +kernel

private theorem ok_root_9_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_5.l suffix11988 = some suffix12057 := by decide +kernel

private theorem ok_root_9_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_8.l T5_5.r suffix12057 = some suffix12062 := by decide +kernel

private theorem ok_root_9_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_5.l suffix12062 = some suffix12127 := by decide +kernel

private theorem ok_root_9_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_8.r T5_5.r suffix12127 = some suffix12148 := by decide +kernel

private theorem ok_root_9_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_8.v).add T5_5.v) T1_4 T2_7 T3_9 T4_8 T5_5 suffix10322 = some suffix12148 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_8 T5_5 suffix10323 = some suffix12148
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10334)
            · exact ok_root_9_8_5_b0
            · exact ok_root_9_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
            · exact ok_root_9_8_5_b2
            · exact ok_root_9_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10341)
            · exact ok_root_9_8_5_b4
            · exact ok_root_9_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
            · exact ok_root_9_8_5_b6
            · exact ok_root_9_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10378)
            · exact ok_root_9_8_5_b8
            · exact ok_root_9_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10394)
            · exact ok_root_9_8_5_b10
            · exact ok_root_9_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
            · exact ok_root_9_8_5_b12
            · exact ok_root_9_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10407)
            · exact ok_root_9_8_5_b14
            · exact ok_root_9_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10435)
            · exact ok_root_9_8_5_b16
            · exact ok_root_9_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10446)
            · exact ok_root_9_8_5_b18
            · exact ok_root_9_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
            · exact ok_root_9_8_5_b20
            · exact ok_root_9_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
            · exact ok_root_9_8_5_b22
            · exact ok_root_9_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
            · exact ok_root_9_8_5_b24
            · exact ok_root_9_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11870)
            · exact ok_root_9_8_5_b26
            · exact ok_root_9_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12057)
            · exact ok_root_9_8_5_b28
            · exact ok_root_9_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12127)
            · exact ok_root_9_8_5_b30
            · exact ok_root_9_8_5_b31

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix12148 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix12154 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix12154 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8_9 : run_root_9_8 T5_9 suffix12154 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix12154 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix12154 = some suffix12154 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix9922 = some suffix12154 := by
  have h12 : allH [] run_root_9_8 suffix12154 = some suffix12154 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12154 = some suffix12167 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12167 = some suffix12167 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12167 = some suffix12167 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9238 = some suffix12167 := by
  have h12 : allH [] run_root_9 suffix12167 = some suffix12167 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12167 = some suffix12179 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12179 = some suffix12181 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_7.v) T1_4 T2_7 L3 L4 L5 suffix0 = some suffix12181 := by
  have h12 : allH [] run_root suffix12181 = some suffix12181 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_4_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_4 T2_7 L3 L4 L5 hs_4_7 = true := by
  rw [Replay04_07.original]
  exact Replay04_07.checked
#print axioms sub2_4_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_4_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
