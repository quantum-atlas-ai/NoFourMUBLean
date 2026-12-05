import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_3.v).add v.v) T1_0 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix79 = some suffix282 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add v.v) T1_0 T2_3 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix282 = some suffix282 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix282 = some suffix284 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix284 = some suffix371 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_3 T3_8 T4_3 v

private theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.l suffix372 = some suffix373 := by decide +kernel

private theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.r suffix373 = some suffix406 := by decide +kernel

private theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.l suffix406 = some suffix407 := by decide +kernel

private theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.r suffix407 = some suffix600 := by decide +kernel

private theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.l suffix600 = some suffix601 := by decide +kernel

private theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.r suffix601 = some suffix617 := by decide +kernel

private theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.l suffix617 = some suffix618 := by decide +kernel

private theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.r suffix618 = some suffix755 := by decide +kernel

private theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.l suffix755 = some suffix756 := by decide +kernel

private theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.r suffix756 = some suffix773 := by decide +kernel

private theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.l suffix773 = some suffix774 := by decide +kernel

private theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.r suffix774 = some suffix791 := by decide +kernel

private theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.l suffix791 = some suffix792 := by decide +kernel

private theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.r suffix792 = some suffix811 := by decide +kernel

private theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.l suffix811 = some suffix812 := by decide +kernel

private theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.r suffix812 = some suffix908 := by decide +kernel

private theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.l suffix908 = some suffix941 := by decide +kernel

private theorem ok_root_8_3_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l suffix942 = some suffix943 := by decide +kernel

private theorem ok_root_8_3_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r suffix943 = some suffix944 := by decide +kernel

private theorem ok_root_8_3_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l suffix944 = some suffix945 := by decide +kernel

private theorem ok_root_8_3_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r suffix945 = some suffix977 := by decide +kernel

private theorem ok_root_8_3_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l suffix977 = some suffix978 := by decide +kernel

private theorem ok_root_8_3_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r suffix978 = some suffix979 := by decide +kernel

private theorem ok_root_8_3_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l suffix979 = some suffix980 := by decide +kernel

private theorem ok_root_8_3_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r suffix980 = some suffix1006 := by decide +kernel

private theorem ok_root_8_3_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l suffix1006 = some suffix1007 := by decide +kernel

private theorem ok_root_8_3_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r suffix1007 = some suffix1008 := by decide +kernel

private theorem ok_root_8_3_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l suffix1008 = some suffix1009 := by decide +kernel

private theorem ok_root_8_3_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r suffix1009 = some suffix1042 := by decide +kernel

private theorem ok_root_8_3_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l suffix1042 = some suffix1043 := by decide +kernel

private theorem ok_root_8_3_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r suffix1043 = some suffix1044 := by decide +kernel

private theorem ok_root_8_3_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l suffix1044 = some suffix1077 := by decide +kernel

private theorem ok_root_8_3_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r suffix1077 = some suffix1110 := by decide +kernel

private theorem ok_root_8_3_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l suffix1110 = some suffix1111 := by decide +kernel

private theorem ok_root_8_3_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r suffix1111 = some suffix1112 := by decide +kernel

private theorem ok_root_8_3_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l suffix1112 = some suffix1113 := by decide +kernel

private theorem ok_root_8_3_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r suffix1113 = some suffix1114 := by decide +kernel

private theorem ok_root_8_3_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l suffix1114 = some suffix1115 := by decide +kernel

private theorem ok_root_8_3_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r suffix1115 = some suffix1116 := by decide +kernel

private theorem ok_root_8_3_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l suffix1116 = some suffix1117 := by decide +kernel

private theorem ok_root_8_3_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r suffix1117 = some suffix1131 := by decide +kernel

private theorem ok_root_8_3_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l suffix1131 = some suffix1163 := by decide +kernel

private theorem ok_root_8_3_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r suffix1163 = some suffix1164 := by decide +kernel

private theorem ok_root_8_3_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l suffix1164 = some suffix1197 := by decide +kernel

private theorem ok_root_8_3_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r suffix1197 = some suffix1229 := by decide +kernel

private theorem ok_root_8_3_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l suffix1229 = some suffix1255 := by decide +kernel

private theorem ok_root_8_3_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r suffix1255 = some suffix1269 := by decide +kernel

private theorem ok_root_8_3_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l suffix1269 = some suffix1302 := by decide +kernel

private theorem ok_root_8_3_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r suffix1302 = some suffix1335 := by decide +kernel

private theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.r suffix941 = some suffix1335 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.r suffix942 = some suffix1335
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_3_0_b17_b0
            · exact ok_root_8_3_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_3_0_b17_b2
            · exact ok_root_8_3_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
            · exact ok_root_8_3_0_b17_b4
            · exact ok_root_8_3_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_8_3_0_b17_b6
            · exact ok_root_8_3_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_8_3_0_b17_b8
            · exact ok_root_8_3_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
            · exact ok_root_8_3_0_b17_b10
            · exact ok_root_8_3_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_8_3_0_b17_b12
            · exact ok_root_8_3_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_8_3_0_b17_b14
            · exact ok_root_8_3_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_8_3_0_b17_b16
            · exact ok_root_8_3_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1113)
            · exact ok_root_8_3_0_b17_b18
            · exact ok_root_8_3_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
            · exact ok_root_8_3_0_b17_b20
            · exact ok_root_8_3_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
            · exact ok_root_8_3_0_b17_b22
            · exact ok_root_8_3_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
            · exact ok_root_8_3_0_b17_b24
            · exact ok_root_8_3_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_8_3_0_b17_b26
            · exact ok_root_8_3_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
            · exact ok_root_8_3_0_b17_b28
            · exact ok_root_8_3_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_8_3_0_b17_b30
            · exact ok_root_8_3_0_b17_b31

private theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_0.l suffix1335 = some suffix1352 := by decide +kernel

private theorem ok_root_8_3_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.l suffix1353 = some suffix1354 := by decide +kernel

private theorem ok_root_8_3_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.r suffix1354 = some suffix1382 := by decide +kernel

private theorem ok_root_8_3_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.l suffix1382 = some suffix1383 := by decide +kernel

private theorem ok_root_8_3_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.r suffix1383 = some suffix1384 := by decide +kernel

private theorem ok_root_8_3_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.r.l T5_0.r.l suffix1384 = some suffix1385 := by decide +kernel

private theorem ok_root_8_3_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.r.l T5_0.r.r suffix1385 = some suffix1418 := by decide +kernel

private theorem ok_root_8_3_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.r.r T5_0.r.l suffix1418 = some suffix1419 := by decide +kernel

private theorem ok_root_8_3_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.r.r T5_0.r.r suffix1419 = some suffix1439 := by decide +kernel

private theorem ok_root_8_3_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.r.l T5_0.r.l suffix1439 = some suffix1440 := by decide +kernel

private theorem ok_root_8_3_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.r.l T5_0.r.r suffix1440 = some suffix1473 := by decide +kernel

private theorem ok_root_8_3_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.r.r T5_0.r.l suffix1473 = some suffix1474 := by decide +kernel

private theorem ok_root_8_3_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.r.r T5_0.r.r suffix1474 = some suffix1475 := by decide +kernel

private theorem ok_root_8_3_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.r.l T5_0.r.l suffix1475 = some suffix1508 := by decide +kernel

private theorem ok_root_8_3_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.r.l T5_0.r.r suffix1508 = some suffix1541 := by decide +kernel

private theorem ok_root_8_3_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.r.r T5_0.r.l suffix1541 = some suffix1542 := by decide +kernel

private theorem ok_root_8_3_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.r.r T5_0.r.r suffix1542 = some suffix1575 := by decide +kernel

private theorem ok_root_8_3_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.l suffix1575 = some suffix1576 := by decide +kernel

private theorem ok_root_8_3_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.r suffix1576 = some suffix1577 := by decide +kernel

private theorem ok_root_8_3_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.l suffix1577 = some suffix1578 := by decide +kernel

private theorem ok_root_8_3_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.r suffix1578 = some suffix1579 := by decide +kernel

private theorem ok_root_8_3_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.r.l T5_0.r.l suffix1579 = some suffix1580 := by decide +kernel

private theorem ok_root_8_3_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.r.l T5_0.r.r suffix1580 = some suffix1581 := by decide +kernel

private theorem ok_root_8_3_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.r.r T5_0.r.l suffix1581 = some suffix1582 := by decide +kernel

private theorem ok_root_8_3_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.r.r T5_0.r.r suffix1582 = some suffix1583 := by decide +kernel

private theorem ok_root_8_3_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.r.l T5_0.r.l suffix1583 = some suffix1609 := by decide +kernel

private theorem ok_root_8_3_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.r.l T5_0.r.r suffix1609 = some suffix1640 := by decide +kernel

private theorem ok_root_8_3_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.r.r T5_0.r.l suffix1640 = some suffix1641 := by decide +kernel

private theorem ok_root_8_3_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.r.r T5_0.r.r suffix1641 = some suffix1642 := by decide +kernel

private theorem ok_root_8_3_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.r.l T5_0.r.l suffix1642 = some suffix1675 := by decide +kernel

private theorem ok_root_8_3_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.r.l T5_0.r.r suffix1675 = some suffix1708 := by decide +kernel

private theorem ok_root_8_3_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.r.r T5_0.r.l suffix1708 = some suffix1709 := by decide +kernel

private theorem ok_root_8_3_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.r.r T5_0.r.r suffix1709 = some suffix1742 := by decide +kernel

private theorem ok_root_8_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_0.r suffix1352 = some suffix1742 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.l T4_3.r T5_0.r suffix1353 = some suffix1742
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1439)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_8_3_0_b19_b0
            · exact ok_root_8_3_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
            · exact ok_root_8_3_0_b19_b2
            · exact ok_root_8_3_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
            · exact ok_root_8_3_0_b19_b4
            · exact ok_root_8_3_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
            · exact ok_root_8_3_0_b19_b6
            · exact ok_root_8_3_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
            · exact ok_root_8_3_0_b19_b8
            · exact ok_root_8_3_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1474)
            · exact ok_root_8_3_0_b19_b10
            · exact ok_root_8_3_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
            · exact ok_root_8_3_0_b19_b12
            · exact ok_root_8_3_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1542)
            · exact ok_root_8_3_0_b19_b14
            · exact ok_root_8_3_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
            · exact ok_root_8_3_0_b19_b16
            · exact ok_root_8_3_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
            · exact ok_root_8_3_0_b19_b18
            · exact ok_root_8_3_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1580)
            · exact ok_root_8_3_0_b19_b20
            · exact ok_root_8_3_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
            · exact ok_root_8_3_0_b19_b22
            · exact ok_root_8_3_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
            · exact ok_root_8_3_0_b19_b24
            · exact ok_root_8_3_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
            · exact ok_root_8_3_0_b19_b26
            · exact ok_root_8_3_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1675)
            · exact ok_root_8_3_0_b19_b28
            · exact ok_root_8_3_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
            · exact ok_root_8_3_0_b19_b30
            · exact ok_root_8_3_0_b19_b31

private theorem ok_root_8_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_0.l suffix1742 = some suffix1758 := by decide +kernel

private theorem ok_root_8_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_0.r suffix1758 = some suffix1863 := by decide +kernel

private theorem ok_root_8_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_0.l suffix1863 = some suffix1882 := by decide +kernel

private theorem ok_root_8_3_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_8_3_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1884 = some suffix1911 := by decide +kernel

private theorem ok_root_8_3_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1911 = some suffix1912 := by decide +kernel

private theorem ok_root_8_3_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1912 = some suffix1938 := by decide +kernel

private theorem ok_root_8_3_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1938 = some suffix1939 := by decide +kernel

private theorem ok_root_8_3_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1939 = some suffix1940 := by decide +kernel

private theorem ok_root_8_3_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1940 = some suffix1941 := by decide +kernel

private theorem ok_root_8_3_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1941 = some suffix1942 := by decide +kernel

private theorem ok_root_8_3_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1942 = some suffix1975 := by decide +kernel

private theorem ok_root_8_3_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1975 = some suffix2008 := by decide +kernel

private theorem ok_root_8_3_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix2008 = some suffix2009 := by decide +kernel

private theorem ok_root_8_3_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix2009 = some suffix2042 := by decide +kernel

private theorem ok_root_8_3_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix2042 = some suffix2043 := by decide +kernel

private theorem ok_root_8_3_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix2043 = some suffix2073 := by decide +kernel

private theorem ok_root_8_3_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix2073 = some suffix2074 := by decide +kernel

private theorem ok_root_8_3_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix2074 = some suffix2107 := by decide +kernel

private theorem ok_root_8_3_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix2107 = some suffix2108 := by decide +kernel

private theorem ok_root_8_3_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix2108 = some suffix2127 := by decide +kernel

private theorem ok_root_8_3_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix2127 = some suffix2128 := by decide +kernel

private theorem ok_root_8_3_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix2128 = some suffix2129 := by decide +kernel

private theorem ok_root_8_3_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix2129 = some suffix2130 := by decide +kernel

private theorem ok_root_8_3_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix2130 = some suffix2131 := by decide +kernel

private theorem ok_root_8_3_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix2131 = some suffix2132 := by decide +kernel

private theorem ok_root_8_3_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix2132 = some suffix2133 := by decide +kernel

private theorem ok_root_8_3_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix2133 = some suffix2166 := by decide +kernel

private theorem ok_root_8_3_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix2166 = some suffix2199 := by decide +kernel

private theorem ok_root_8_3_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix2199 = some suffix2200 := by decide +kernel

private theorem ok_root_8_3_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix2200 = some suffix2233 := by decide +kernel

private theorem ok_root_8_3_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix2233 = some suffix2234 := by decide +kernel

private theorem ok_root_8_3_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix2234 = some suffix2263 := by decide +kernel

private theorem ok_root_8_3_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix2263 = some suffix2264 := by decide +kernel

private theorem ok_root_8_3_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_8_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_0.r suffix1882 = some suffix2297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.r T4_3.r T5_0.r suffix1883 = some suffix2297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
            · exact ok_root_8_3_0_b23_b0
            · exact ok_root_8_3_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_8_3_0_b23_b2
            · exact ok_root_8_3_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_8_3_0_b23_b4
            · exact ok_root_8_3_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1941)
            · exact ok_root_8_3_0_b23_b6
            · exact ok_root_8_3_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_8_3_0_b23_b8
            · exact ok_root_8_3_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_8_3_0_b23_b10
            · exact ok_root_8_3_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
            · exact ok_root_8_3_0_b23_b12
            · exact ok_root_8_3_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
            · exact ok_root_8_3_0_b23_b14
            · exact ok_root_8_3_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2108)
            · exact ok_root_8_3_0_b23_b16
            · exact ok_root_8_3_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_8_3_0_b23_b18
            · exact ok_root_8_3_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2130)
            · exact ok_root_8_3_0_b23_b20
            · exact ok_root_8_3_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_8_3_0_b23_b22
            · exact ok_root_8_3_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2166)
            · exact ok_root_8_3_0_b23_b24
            · exact ok_root_8_3_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2200)
            · exact ok_root_8_3_0_b23_b26
            · exact ok_root_8_3_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
            · exact ok_root_8_3_0_b23_b28
            · exact ok_root_8_3_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_8_3_0_b23_b30
            · exact ok_root_8_3_0_b23_b31

private theorem ok_root_8_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_0.l suffix2297 = some suffix2490 := by decide +kernel

private theorem ok_root_8_3_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.l.l T5_0.r.l suffix2491 = some suffix2492 := by decide +kernel

private theorem ok_root_8_3_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.l.l T5_0.r.r suffix2492 = some suffix2493 := by decide +kernel

private theorem ok_root_8_3_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.l.r T5_0.r.l suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_8_3_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.l.r T5_0.r.r suffix2494 = some suffix2520 := by decide +kernel

private theorem ok_root_8_3_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.l.l T5_0.r.l suffix2520 = some suffix2521 := by decide +kernel

private theorem ok_root_8_3_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.l.l T5_0.r.r suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_8_3_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.l.r T5_0.r.l suffix2522 = some suffix2555 := by decide +kernel

private theorem ok_root_8_3_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.l.r T5_0.r.r suffix2555 = some suffix2588 := by decide +kernel

private theorem ok_root_8_3_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.l.l T5_0.r.l suffix2588 = some suffix2589 := by decide +kernel

private theorem ok_root_8_3_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.l.l T5_0.r.r suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_8_3_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.l.r T5_0.r.l suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_3_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.l.r T5_0.r.r suffix2591 = some suffix2592 := by decide +kernel

private theorem ok_root_8_3_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.l.l T5_0.r.l suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_8_3_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.l.l T5_0.r.r suffix2593 = some suffix2594 := by decide +kernel

private theorem ok_root_8_3_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.l.r T5_0.r.l suffix2594 = some suffix2595 := by decide +kernel

private theorem ok_root_8_3_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.l.r T5_0.r.r suffix2595 = some suffix2596 := by decide +kernel

private theorem ok_root_8_3_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.l.l T5_0.r.l suffix2596 = some suffix2624 := by decide +kernel

private theorem ok_root_8_3_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.l.l T5_0.r.r suffix2624 = some suffix2625 := by decide +kernel

private theorem ok_root_8_3_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.l.r T5_0.r.l suffix2625 = some suffix2658 := by decide +kernel

private theorem ok_root_8_3_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.l.r T5_0.r.r suffix2658 = some suffix2689 := by decide +kernel

private theorem ok_root_8_3_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.l.l T5_0.r.l suffix2689 = some suffix2722 := by decide +kernel

private theorem ok_root_8_3_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.l.l T5_0.r.r suffix2722 = some suffix2723 := by decide +kernel

private theorem ok_root_8_3_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.l.r T5_0.r.l suffix2723 = some suffix2756 := by decide +kernel

private theorem ok_root_8_3_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.l.r T5_0.r.r suffix2756 = some suffix2789 := by decide +kernel

private theorem ok_root_8_3_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.l.l T5_0.r.l suffix2789 = some suffix2790 := by decide +kernel

private theorem ok_root_8_3_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.l.l T5_0.r.r suffix2790 = some suffix2791 := by decide +kernel

private theorem ok_root_8_3_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.l.r T5_0.r.l suffix2791 = some suffix2792 := by decide +kernel

private theorem ok_root_8_3_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.l.r T5_0.r.r suffix2792 = some suffix2793 := by decide +kernel

private theorem ok_root_8_3_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.l.l T5_0.r.l suffix2793 = some suffix2813 := by decide +kernel

private theorem ok_root_8_3_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.l.l T5_0.r.r suffix2813 = some suffix2814 := by decide +kernel

private theorem ok_root_8_3_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.l.r T5_0.r.l suffix2814 = some suffix2847 := by decide +kernel

private theorem ok_root_8_3_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.l.r T5_0.r.r suffix2847 = some suffix2880 := by decide +kernel

private theorem ok_root_8_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_0.r suffix2490 = some suffix2880 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.l T4_3.l T5_0.r suffix2491 = some suffix2880
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2596)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_8_3_0_b25_b0
            · exact ok_root_8_3_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_8_3_0_b25_b2
            · exact ok_root_8_3_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
            · exact ok_root_8_3_0_b25_b4
            · exact ok_root_8_3_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_3_0_b25_b6
            · exact ok_root_8_3_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_8_3_0_b25_b8
            · exact ok_root_8_3_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_3_0_b25_b10
            · exact ok_root_8_3_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
            · exact ok_root_8_3_0_b25_b12
            · exact ok_root_8_3_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
            · exact ok_root_8_3_0_b25_b14
            · exact ok_root_8_3_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
            · exact ok_root_8_3_0_b25_b16
            · exact ok_root_8_3_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
            · exact ok_root_8_3_0_b25_b18
            · exact ok_root_8_3_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_8_3_0_b25_b20
            · exact ok_root_8_3_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_8_3_0_b25_b22
            · exact ok_root_8_3_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_8_3_0_b25_b24
            · exact ok_root_8_3_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_8_3_0_b25_b26
            · exact ok_root_8_3_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
            · exact ok_root_8_3_0_b25_b28
            · exact ok_root_8_3_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_8_3_0_b25_b30
            · exact ok_root_8_3_0_b25_b31

private theorem ok_root_8_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_3.r T5_0.l suffix2880 = some suffix2897 := by decide +kernel

private theorem ok_root_8_3_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix2898 = some suffix2899 := by decide +kernel

private theorem ok_root_8_3_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix2899 = some suffix2926 := by decide +kernel

private theorem ok_root_8_3_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix2926 = some suffix2927 := by decide +kernel

private theorem ok_root_8_3_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix2927 = some suffix2928 := by decide +kernel

private theorem ok_root_8_3_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix2928 = some suffix2961 := by decide +kernel

private theorem ok_root_8_3_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix2961 = some suffix2994 := by decide +kernel

private theorem ok_root_8_3_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix2994 = some suffix2995 := by decide +kernel

private theorem ok_root_8_3_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix2995 = some suffix3028 := by decide +kernel

private theorem ok_root_8_3_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_8_3_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix3029 = some suffix3030 := by decide +kernel

private theorem ok_root_8_3_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix3030 = some suffix3031 := by decide +kernel

private theorem ok_root_8_3_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix3031 = some suffix3032 := by decide +kernel

private theorem ok_root_8_3_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix3032 = some suffix3033 := by decide +kernel

private theorem ok_root_8_3_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix3033 = some suffix3063 := by decide +kernel

private theorem ok_root_8_3_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix3063 = some suffix3064 := by decide +kernel

private theorem ok_root_8_3_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix3064 = some suffix3090 := by decide +kernel

private theorem ok_root_8_3_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix3090 = some suffix3117 := by decide +kernel

private theorem ok_root_8_3_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix3117 = some suffix3149 := by decide +kernel

private theorem ok_root_8_3_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix3149 = some suffix3150 := by decide +kernel

private theorem ok_root_8_3_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix3150 = some suffix3151 := by decide +kernel

private theorem ok_root_8_3_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix3151 = some suffix3184 := by decide +kernel

private theorem ok_root_8_3_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix3184 = some suffix3217 := by decide +kernel

private theorem ok_root_8_3_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix3217 = some suffix3247 := by decide +kernel

private theorem ok_root_8_3_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix3247 = some suffix3280 := by decide +kernel

private theorem ok_root_8_3_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix3280 = some suffix3281 := by decide +kernel

private theorem ok_root_8_3_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_8_3_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_8_3_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix3283 = some suffix3284 := by decide +kernel

private theorem ok_root_8_3_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix3284 = some suffix3317 := by decide +kernel

private theorem ok_root_8_3_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix3317 = some suffix3350 := by decide +kernel

private theorem ok_root_8_3_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix3350 = some suffix3376 := by decide +kernel

private theorem ok_root_8_3_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix3376 = some suffix3409 := by decide +kernel

private theorem ok_root_8_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_3.r T5_0.r suffix2897 = some suffix3409 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.l T4_3.r T5_0.r suffix2898 = some suffix3409
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_8_3_0_b27_b0
            · exact ok_root_8_3_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_8_3_0_b27_b2
            · exact ok_root_8_3_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
            · exact ok_root_8_3_0_b27_b4
            · exact ok_root_8_3_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
            · exact ok_root_8_3_0_b27_b6
            · exact ok_root_8_3_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_8_3_0_b27_b8
            · exact ok_root_8_3_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_8_3_0_b27_b10
            · exact ok_root_8_3_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
            · exact ok_root_8_3_0_b27_b12
            · exact ok_root_8_3_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3064)
            · exact ok_root_8_3_0_b27_b14
            · exact ok_root_8_3_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_8_3_0_b27_b16
            · exact ok_root_8_3_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_8_3_0_b27_b18
            · exact ok_root_8_3_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_8_3_0_b27_b20
            · exact ok_root_8_3_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_8_3_0_b27_b22
            · exact ok_root_8_3_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_8_3_0_b27_b24
            · exact ok_root_8_3_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_8_3_0_b27_b26
            · exact ok_root_8_3_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3317)
            · exact ok_root_8_3_0_b27_b28
            · exact ok_root_8_3_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
            · exact ok_root_8_3_0_b27_b30
            · exact ok_root_8_3_0_b27_b31

private theorem ok_root_8_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_3.l T5_0.l suffix3409 = some suffix3546 := by decide +kernel

private theorem ok_root_8_3_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix3547 = some suffix3548 := by decide +kernel

private theorem ok_root_8_3_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix3548 = some suffix3549 := by decide +kernel

private theorem ok_root_8_3_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix3549 = some suffix3582 := by decide +kernel

private theorem ok_root_8_3_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r suffix3582 = some suffix3615 := by decide +kernel

private theorem ok_root_8_3_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l suffix3615 = some suffix3616 := by decide +kernel

private theorem ok_root_8_3_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r suffix3616 = some suffix3617 := by decide +kernel

private theorem ok_root_8_3_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l suffix3617 = some suffix3618 := by decide +kernel

private theorem ok_root_8_3_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r suffix3618 = some suffix3619 := by decide +kernel

private theorem ok_root_8_3_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l suffix3619 = some suffix3620 := by decide +kernel

private theorem ok_root_8_3_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r suffix3620 = some suffix3621 := by decide +kernel

private theorem ok_root_8_3_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l suffix3621 = some suffix3622 := by decide +kernel

private theorem ok_root_8_3_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r suffix3622 = some suffix3623 := by decide +kernel

private theorem ok_root_8_3_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l suffix3623 = some suffix3624 := by decide +kernel

private theorem ok_root_8_3_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r suffix3624 = some suffix3625 := by decide +kernel

private theorem ok_root_8_3_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l suffix3625 = some suffix3626 := by decide +kernel

private theorem ok_root_8_3_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_8_3_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix3627 = some suffix3654 := by decide +kernel

private theorem ok_root_8_3_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix3654 = some suffix3673 := by decide +kernel

private theorem ok_root_8_3_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix3673 = some suffix3706 := by decide +kernel

private theorem ok_root_8_3_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r suffix3706 = some suffix3739 := by decide +kernel

private theorem ok_root_8_3_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l suffix3739 = some suffix3740 := by decide +kernel

private theorem ok_root_8_3_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r suffix3740 = some suffix3741 := by decide +kernel

private theorem ok_root_8_3_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l suffix3741 = some suffix3771 := by decide +kernel

private theorem ok_root_8_3_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r suffix3771 = some suffix3800 := by decide +kernel

private theorem ok_root_8_3_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l suffix3800 = some suffix3826 := by decide +kernel

private theorem ok_root_8_3_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r suffix3826 = some suffix3827 := by decide +kernel

private theorem ok_root_8_3_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l suffix3827 = some suffix3860 := by decide +kernel

private theorem ok_root_8_3_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r suffix3860 = some suffix3893 := by decide +kernel

private theorem ok_root_8_3_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l suffix3893 = some suffix3894 := by decide +kernel

private theorem ok_root_8_3_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r suffix3894 = some suffix3895 := by decide +kernel

private theorem ok_root_8_3_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l suffix3895 = some suffix3928 := by decide +kernel

private theorem ok_root_8_3_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r suffix3928 = some suffix3961 := by decide +kernel

private theorem ok_root_8_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_3.l T5_0.r suffix3546 = some suffix3961 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_3.l T5_0.r suffix3547 = some suffix3961
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3548)
            · exact ok_root_8_3_0_b29_b0
            · exact ok_root_8_3_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_8_3_0_b29_b2
            · exact ok_root_8_3_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3616)
            · exact ok_root_8_3_0_b29_b4
            · exact ok_root_8_3_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_8_3_0_b29_b6
            · exact ok_root_8_3_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3620)
            · exact ok_root_8_3_0_b29_b8
            · exact ok_root_8_3_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3622)
            · exact ok_root_8_3_0_b29_b10
            · exact ok_root_8_3_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
            · exact ok_root_8_3_0_b29_b12
            · exact ok_root_8_3_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_8_3_0_b29_b14
            · exact ok_root_8_3_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
            · exact ok_root_8_3_0_b29_b16
            · exact ok_root_8_3_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
            · exact ok_root_8_3_0_b29_b18
            · exact ok_root_8_3_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_8_3_0_b29_b20
            · exact ok_root_8_3_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
            · exact ok_root_8_3_0_b29_b22
            · exact ok_root_8_3_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
            · exact ok_root_8_3_0_b29_b24
            · exact ok_root_8_3_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
            · exact ok_root_8_3_0_b29_b26
            · exact ok_root_8_3_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3894)
            · exact ok_root_8_3_0_b29_b28
            · exact ok_root_8_3_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
            · exact ok_root_8_3_0_b29_b30
            · exact ok_root_8_3_0_b29_b31

private theorem ok_root_8_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_3.r T5_0.l suffix3961 = some suffix4057 := by decide +kernel

private theorem ok_root_8_3_0_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.l suffix4058 = some suffix4091 := by decide +kernel

private theorem ok_root_8_3_0_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.r suffix4091 = some suffix4124 := by decide +kernel

private theorem ok_root_8_3_0_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.l suffix4124 = some suffix4125 := by decide +kernel

private theorem ok_root_8_3_0_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.r suffix4125 = some suffix4158 := by decide +kernel

private theorem ok_root_8_3_0_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.l suffix4158 = some suffix4159 := by decide +kernel

private theorem ok_root_8_3_0_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.r suffix4159 = some suffix4192 := by decide +kernel

private theorem ok_root_8_3_0_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.l suffix4192 = some suffix4193 := by decide +kernel

private theorem ok_root_8_3_0_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.r suffix4193 = some suffix4226 := by decide +kernel

private theorem ok_root_8_3_0_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.l suffix4226 = some suffix4227 := by decide +kernel

private theorem ok_root_8_3_0_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.r suffix4227 = some suffix4260 := by decide +kernel

private theorem ok_root_8_3_0_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.l suffix4260 = some suffix4261 := by decide +kernel

private theorem ok_root_8_3_0_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.r suffix4261 = some suffix4294 := by decide +kernel

private theorem ok_root_8_3_0_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.l suffix4294 = some suffix4295 := by decide +kernel

private theorem ok_root_8_3_0_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.r suffix4295 = some suffix4328 := by decide +kernel

private theorem ok_root_8_3_0_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.l suffix4328 = some suffix4329 := by decide +kernel

private theorem ok_root_8_3_0_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.r suffix4329 = some suffix4362 := by decide +kernel

private theorem ok_root_8_3_0_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.l suffix4362 = some suffix4395 := by decide +kernel

private theorem ok_root_8_3_0_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.l T5_0.r.r suffix4395 = some suffix4428 := by decide +kernel

private theorem ok_root_8_3_0_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.l suffix4428 = some suffix4461 := by decide +kernel

private theorem ok_root_8_3_0_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.r T5_0.r.r suffix4461 = some suffix4494 := by decide +kernel

private theorem ok_root_8_3_0_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.l suffix4494 = some suffix4527 := by decide +kernel

private theorem ok_root_8_3_0_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.l T5_0.r.r suffix4527 = some suffix4560 := by decide +kernel

private theorem ok_root_8_3_0_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.l suffix4560 = some suffix4593 := by decide +kernel

private theorem ok_root_8_3_0_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.r T5_0.r.r suffix4593 = some suffix4626 := by decide +kernel

private theorem ok_root_8_3_0_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.l suffix4626 = some suffix4659 := by decide +kernel

private theorem ok_root_8_3_0_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.l T5_0.r.r suffix4659 = some suffix4692 := by decide +kernel

private theorem ok_root_8_3_0_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.l suffix4692 = some suffix4725 := by decide +kernel

private theorem ok_root_8_3_0_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.r T5_0.r.r suffix4725 = some suffix4758 := by decide +kernel

private theorem ok_root_8_3_0_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.l suffix4758 = some suffix4791 := by decide +kernel

private theorem ok_root_8_3_0_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.l T5_0.r.r suffix4791 = some suffix4824 := by decide +kernel

private theorem ok_root_8_3_0_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.l suffix4824 = some suffix4857 := by decide +kernel

private theorem ok_root_8_3_0_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.r T5_0.r.r suffix4857 = some suffix4890 := by decide +kernel

private theorem ok_root_8_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_3.r T5_0.r suffix4057 = some suffix4890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_3.r T5_0.r suffix4058 = some suffix4890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4362)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4226)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_8_3_0_b31_b0
            · exact ok_root_8_3_0_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_8_3_0_b31_b2
            · exact ok_root_8_3_0_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4159)
            · exact ok_root_8_3_0_b31_b4
            · exact ok_root_8_3_0_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4193)
            · exact ok_root_8_3_0_b31_b6
            · exact ok_root_8_3_0_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4227)
            · exact ok_root_8_3_0_b31_b8
            · exact ok_root_8_3_0_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_8_3_0_b31_b10
            · exact ok_root_8_3_0_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4295)
            · exact ok_root_8_3_0_b31_b12
            · exact ok_root_8_3_0_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4329)
            · exact ok_root_8_3_0_b31_b14
            · exact ok_root_8_3_0_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4395)
            · exact ok_root_8_3_0_b31_b16
            · exact ok_root_8_3_0_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_8_3_0_b31_b18
            · exact ok_root_8_3_0_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4527)
            · exact ok_root_8_3_0_b31_b20
            · exact ok_root_8_3_0_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
            · exact ok_root_8_3_0_b31_b22
            · exact ok_root_8_3_0_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
            · exact ok_root_8_3_0_b31_b24
            · exact ok_root_8_3_0_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
            · exact ok_root_8_3_0_b31_b26
            · exact ok_root_8_3_0_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4791)
            · exact ok_root_8_3_0_b31_b28
            · exact ok_root_8_3_0_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
            · exact ok_root_8_3_0_b31_b30
            · exact ok_root_8_3_0_b31_b31

private theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_0 T2_3 T3_8 T4_3 T5_0 suffix371 = some suffix4890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_3 T5_0 suffix372 = some suffix4890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2490)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

private theorem ok_root_8_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.l suffix4891 = some suffix4904 := by decide +kernel

private theorem ok_root_8_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_1.r suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_8_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.l suffix4905 = some suffix5000 := by decide +kernel

private theorem ok_root_8_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_1.r suffix5000 = some suffix5001 := by decide +kernel

private theorem ok_root_8_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.l suffix5001 = some suffix5002 := by decide +kernel

private theorem ok_root_8_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_1.r suffix5002 = some suffix5002 := by decide +kernel

private theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.l suffix5002 = some suffix5120 := by decide +kernel

private theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_1.r suffix5120 = some suffix5121 := by decide +kernel

private theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.l suffix5121 = some suffix5125 := by decide +kernel

private theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_1.r suffix5125 = some suffix5125 := by decide +kernel

private theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.l suffix5125 = some suffix5147 := by decide +kernel

private theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_1.r suffix5147 = some suffix5148 := by decide +kernel

private theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.l suffix5148 = some suffix5149 := by decide +kernel

private theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_1.r suffix5149 = some suffix5149 := by decide +kernel

private theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.l suffix5149 = some suffix5237 := by decide +kernel

private theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_1.r suffix5237 = some suffix5238 := by decide +kernel

private theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.l suffix5238 = some suffix5257 := by decide +kernel

private theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_1.r suffix5257 = some suffix5258 := by decide +kernel

private theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.l suffix5258 = some suffix5480 := by decide +kernel

private theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_1.r suffix5480 = some suffix5481 := by decide +kernel

private theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.l suffix5481 = some suffix5492 := by decide +kernel

private theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.l T5_1.r suffix5492 = some suffix5492 := by decide +kernel

private theorem ok_root_8_3_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix5493 = some suffix5510 := by decide +kernel

private theorem ok_root_8_3_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix5510 = some suffix5511 := by decide +kernel

private theorem ok_root_8_3_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix5511 = some suffix5531 := by decide +kernel

private theorem ok_root_8_3_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix5531 = some suffix5532 := by decide +kernel

private theorem ok_root_8_3_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix5532 = some suffix5533 := by decide +kernel

private theorem ok_root_8_3_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix5533 = some suffix5533 := by decide +kernel

private theorem ok_root_8_3_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix5533 = some suffix5540 := by decide +kernel

private theorem ok_root_8_3_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix5540 = some suffix5541 := by decide +kernel

private theorem ok_root_8_3_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix5541 = some suffix5574 := by decide +kernel

private theorem ok_root_8_3_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix5574 = some suffix5575 := by decide +kernel

private theorem ok_root_8_3_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix5575 = some suffix5608 := by decide +kernel

private theorem ok_root_8_3_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix5608 = some suffix5636 := by decide +kernel

private theorem ok_root_8_3_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix5636 = some suffix5637 := by decide +kernel

private theorem ok_root_8_3_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix5637 = some suffix5638 := by decide +kernel

private theorem ok_root_8_3_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix5638 = some suffix5671 := by decide +kernel

private theorem ok_root_8_3_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix5671 = some suffix5690 := by decide +kernel

private theorem ok_root_8_3_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix5690 = some suffix5691 := by decide +kernel

private theorem ok_root_8_3_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix5691 = some suffix5692 := by decide +kernel

private theorem ok_root_8_3_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix5692 = some suffix5705 := by decide +kernel

private theorem ok_root_8_3_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix5705 = some suffix5706 := by decide +kernel

private theorem ok_root_8_3_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix5706 = some suffix5707 := by decide +kernel

private theorem ok_root_8_3_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix5707 = some suffix5707 := by decide +kernel

private theorem ok_root_8_3_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix5707 = some suffix5708 := by decide +kernel

private theorem ok_root_8_3_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix5708 = some suffix5709 := by decide +kernel

private theorem ok_root_8_3_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix5709 = some suffix5741 := by decide +kernel

private theorem ok_root_8_3_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix5741 = some suffix5742 := by decide +kernel

private theorem ok_root_8_3_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix5742 = some suffix5775 := by decide +kernel

private theorem ok_root_8_3_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix5775 = some suffix5798 := by decide +kernel

private theorem ok_root_8_3_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix5798 = some suffix5818 := by decide +kernel

private theorem ok_root_8_3_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix5818 = some suffix5819 := by decide +kernel

private theorem ok_root_8_3_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix5819 = some suffix5851 := by decide +kernel

private theorem ok_root_8_3_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix5851 = some suffix5868 := by decide +kernel

private theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.l suffix5492 = some suffix5868 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.l suffix5493 = some suffix5868
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5690)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5541)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5510)
            · exact ok_root_8_3_1_b22_b0
            · exact ok_root_8_3_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5531)
            · exact ok_root_8_3_1_b22_b2
            · exact ok_root_8_3_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5533)
            · exact ok_root_8_3_1_b22_b4
            · exact ok_root_8_3_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_8_3_1_b22_b6
            · exact ok_root_8_3_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_8_3_1_b22_b8
            · exact ok_root_8_3_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
            · exact ok_root_8_3_1_b22_b10
            · exact ok_root_8_3_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
            · exact ok_root_8_3_1_b22_b12
            · exact ok_root_8_3_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
            · exact ok_root_8_3_1_b22_b14
            · exact ok_root_8_3_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5691)
            · exact ok_root_8_3_1_b22_b16
            · exact ok_root_8_3_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
            · exact ok_root_8_3_1_b22_b18
            · exact ok_root_8_3_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5707)
            · exact ok_root_8_3_1_b22_b20
            · exact ok_root_8_3_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5708)
            · exact ok_root_8_3_1_b22_b22
            · exact ok_root_8_3_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5741)
            · exact ok_root_8_3_1_b22_b24
            · exact ok_root_8_3_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5775)
            · exact ok_root_8_3_1_b22_b26
            · exact ok_root_8_3_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5818)
            · exact ok_root_8_3_1_b22_b28
            · exact ok_root_8_3_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_8_3_1_b22_b30
            · exact ok_root_8_3_1_b22_b31

private theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_3.r T5_1.r suffix5868 = some suffix5869 := by decide +kernel

private theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.l suffix5869 = some suffix5886 := by decide +kernel

private theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_3.l T5_1.r suffix5886 = some suffix5886 := by decide +kernel

private theorem ok_root_8_3_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.l suffix5887 = some suffix5888 := by decide +kernel

private theorem ok_root_8_3_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.r suffix5888 = some suffix5889 := by decide +kernel

private theorem ok_root_8_3_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.l suffix5889 = some suffix5890 := by decide +kernel

private theorem ok_root_8_3_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.r suffix5890 = some suffix5891 := by decide +kernel

private theorem ok_root_8_3_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.l suffix5891 = some suffix5924 := by decide +kernel

private theorem ok_root_8_3_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.r suffix5924 = some suffix5925 := by decide +kernel

private theorem ok_root_8_3_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.l suffix5925 = some suffix5957 := by decide +kernel

private theorem ok_root_8_3_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.r suffix5957 = some suffix5958 := by decide +kernel

private theorem ok_root_8_3_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.l T5_1.l.l suffix5958 = some suffix5959 := by decide +kernel

private theorem ok_root_8_3_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.l T5_1.l.r suffix5959 = some suffix5959 := by decide +kernel

private theorem ok_root_8_3_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.r T5_1.l.l suffix5959 = some suffix5960 := by decide +kernel

private theorem ok_root_8_3_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.l.l T4_3.r.r T5_1.l.r suffix5960 = some suffix5960 := by decide +kernel

private theorem ok_root_8_3_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.l T5_1.l.l suffix5960 = some suffix5983 := by decide +kernel

private theorem ok_root_8_3_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.l T5_1.l.r suffix5983 = some suffix5984 := by decide +kernel

private theorem ok_root_8_3_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.r T5_1.l.l suffix5984 = some suffix6002 := by decide +kernel

private theorem ok_root_8_3_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.l.r T4_3.r.r T5_1.l.r suffix6002 = some suffix6003 := by decide +kernel

private theorem ok_root_8_3_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.l suffix6003 = some suffix6004 := by decide +kernel

private theorem ok_root_8_3_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.l T5_1.l.r suffix6004 = some suffix6005 := by decide +kernel

private theorem ok_root_8_3_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.l suffix6005 = some suffix6006 := by decide +kernel

private theorem ok_root_8_3_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.l.l T4_3.r.r T5_1.l.r suffix6006 = some suffix6007 := by decide +kernel

private theorem ok_root_8_3_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.l suffix6007 = some suffix6040 := by decide +kernel

private theorem ok_root_8_3_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.l T5_1.l.r suffix6040 = some suffix6041 := by decide +kernel

private theorem ok_root_8_3_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.l suffix6041 = some suffix6074 := by decide +kernel

private theorem ok_root_8_3_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.l.r T4_3.r.r T5_1.l.r suffix6074 = some suffix6075 := by decide +kernel

private theorem ok_root_8_3_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.l T5_1.l.l suffix6075 = some suffix6076 := by decide +kernel

private theorem ok_root_8_3_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.l T5_1.l.r suffix6076 = some suffix6076 := by decide +kernel

private theorem ok_root_8_3_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.r T5_1.l.l suffix6076 = some suffix6077 := by decide +kernel

private theorem ok_root_8_3_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.l.l T4_3.r.r T5_1.l.r suffix6077 = some suffix6078 := by decide +kernel

private theorem ok_root_8_3_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.l T5_1.l.l suffix6078 = some suffix6109 := by decide +kernel

private theorem ok_root_8_3_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.l T5_1.l.r suffix6109 = some suffix6110 := by decide +kernel

private theorem ok_root_8_3_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.r T5_1.l.l suffix6110 = some suffix6143 := by decide +kernel

private theorem ok_root_8_3_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.l.r T4_3.r.r T5_1.l.r suffix6143 = some suffix6144 := by decide +kernel

private theorem ok_root_8_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_3.r T5_1.l suffix5886 = some suffix6144 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.l T4_3.r T5_1.l suffix5887 = some suffix6144
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6003)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5888)
            · exact ok_root_8_3_1_b26_b0
            · exact ok_root_8_3_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5890)
            · exact ok_root_8_3_1_b26_b2
            · exact ok_root_8_3_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
            · exact ok_root_8_3_1_b26_b4
            · exact ok_root_8_3_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5957)
            · exact ok_root_8_3_1_b26_b6
            · exact ok_root_8_3_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_8_3_1_b26_b8
            · exact ok_root_8_3_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
            · exact ok_root_8_3_1_b26_b10
            · exact ok_root_8_3_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5983)
            · exact ok_root_8_3_1_b26_b12
            · exact ok_root_8_3_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_8_3_1_b26_b14
            · exact ok_root_8_3_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6004)
            · exact ok_root_8_3_1_b26_b16
            · exact ok_root_8_3_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6006)
            · exact ok_root_8_3_1_b26_b18
            · exact ok_root_8_3_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6040)
            · exact ok_root_8_3_1_b26_b20
            · exact ok_root_8_3_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_8_3_1_b26_b22
            · exact ok_root_8_3_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_8_3_1_b26_b24
            · exact ok_root_8_3_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_3_1_b26_b26
            · exact ok_root_8_3_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
            · exact ok_root_8_3_1_b26_b28
            · exact ok_root_8_3_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6143)
            · exact ok_root_8_3_1_b26_b30
            · exact ok_root_8_3_1_b26_b31

private theorem ok_root_8_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_3.r T5_1.r suffix6144 = some suffix6145 := by decide +kernel

private theorem ok_root_8_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.r T4_3.l T5_1.l suffix6145 = some suffix6189 := by decide +kernel

private theorem ok_root_8_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.r T4_3.l T5_1.r suffix6189 = some suffix6190 := by decide +kernel

private theorem ok_root_8_3_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix6191 = some suffix6224 := by decide +kernel

private theorem ok_root_8_3_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix6224 = some suffix6225 := by decide +kernel

private theorem ok_root_8_3_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix6225 = some suffix6258 := by decide +kernel

private theorem ok_root_8_3_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix6258 = some suffix6291 := by decide +kernel

private theorem ok_root_8_3_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix6291 = some suffix6324 := by decide +kernel

private theorem ok_root_8_3_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix6324 = some suffix6325 := by decide +kernel

private theorem ok_root_8_3_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix6325 = some suffix6358 := by decide +kernel

private theorem ok_root_8_3_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix6358 = some suffix6389 := by decide +kernel

private theorem ok_root_8_3_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix6389 = some suffix6421 := by decide +kernel

private theorem ok_root_8_3_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix6421 = some suffix6422 := by decide +kernel

private theorem ok_root_8_3_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix6422 = some suffix6455 := by decide +kernel

private theorem ok_root_8_3_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix6455 = some suffix6456 := by decide +kernel

private theorem ok_root_8_3_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix6456 = some suffix6457 := by decide +kernel

private theorem ok_root_8_3_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix6457 = some suffix6458 := by decide +kernel

private theorem ok_root_8_3_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix6458 = some suffix6491 := by decide +kernel

private theorem ok_root_8_3_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix6491 = some suffix6522 := by decide +kernel

private theorem ok_root_8_3_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.l suffix6522 = some suffix6555 := by decide +kernel

private theorem ok_root_8_3_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.l T5_1.l.r suffix6555 = some suffix6556 := by decide +kernel

private theorem ok_root_8_3_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.l suffix6556 = some suffix6589 := by decide +kernel

private theorem ok_root_8_3_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_3.r.r T5_1.l.r suffix6589 = some suffix6622 := by decide +kernel

private theorem ok_root_8_3_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.l suffix6622 = some suffix6655 := by decide +kernel

private theorem ok_root_8_3_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.l T5_1.l.r suffix6655 = some suffix6656 := by decide +kernel

private theorem ok_root_8_3_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.l suffix6656 = some suffix6689 := by decide +kernel

private theorem ok_root_8_3_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_3.r.r T5_1.l.r suffix6689 = some suffix6722 := by decide +kernel

private theorem ok_root_8_3_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.l suffix6722 = some suffix6755 := by decide +kernel

private theorem ok_root_8_3_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.l T5_1.l.r suffix6755 = some suffix6756 := by decide +kernel

private theorem ok_root_8_3_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.l suffix6756 = some suffix6789 := by decide +kernel

private theorem ok_root_8_3_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_3.r.r T5_1.l.r suffix6789 = some suffix6822 := by decide +kernel

private theorem ok_root_8_3_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.l suffix6822 = some suffix6855 := by decide +kernel

private theorem ok_root_8_3_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.l T5_1.l.r suffix6855 = some suffix6856 := by decide +kernel

private theorem ok_root_8_3_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.l suffix6856 = some suffix6889 := by decide +kernel

private theorem ok_root_8_3_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_3.r.r T5_1.l.r suffix6889 = some suffix6922 := by decide +kernel

private theorem ok_root_8_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.r T4_3.r T5_1.l suffix6190 = some suffix6922 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_3.r T5_1.l suffix6191 = some suffix6922
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
            · exact ok_root_8_3_1_b30_b0
            · exact ok_root_8_3_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6258)
            · exact ok_root_8_3_1_b30_b2
            · exact ok_root_8_3_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
            · exact ok_root_8_3_1_b30_b4
            · exact ok_root_8_3_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
            · exact ok_root_8_3_1_b30_b6
            · exact ok_root_8_3_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6421)
            · exact ok_root_8_3_1_b30_b8
            · exact ok_root_8_3_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_8_3_1_b30_b10
            · exact ok_root_8_3_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_8_3_1_b30_b12
            · exact ok_root_8_3_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
            · exact ok_root_8_3_1_b30_b14
            · exact ok_root_8_3_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6722)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6555)
            · exact ok_root_8_3_1_b30_b16
            · exact ok_root_8_3_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6589)
            · exact ok_root_8_3_1_b30_b18
            · exact ok_root_8_3_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
            · exact ok_root_8_3_1_b30_b20
            · exact ok_root_8_3_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
            · exact ok_root_8_3_1_b30_b22
            · exact ok_root_8_3_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
            · exact ok_root_8_3_1_b30_b24
            · exact ok_root_8_3_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6789)
            · exact ok_root_8_3_1_b30_b26
            · exact ok_root_8_3_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
            · exact ok_root_8_3_1_b30_b28
            · exact ok_root_8_3_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6889)
            · exact ok_root_8_3_1_b30_b30
            · exact ok_root_8_3_1_b30_b31

private theorem ok_root_8_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.r T4_3.r T5_1.r suffix6922 = some suffix6923 := by decide +kernel

private theorem ok_root_8_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_3.v).add T5_1.v) T1_0 T2_3 T3_8 T4_3 T5_1 suffix4890 = some suffix6923 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_3 T5_1 suffix4891 = some suffix6923
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5238)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_8_3_1_b0
            · exact ok_root_8_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
            · exact ok_root_8_3_1_b2
            · exact ok_root_8_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5002)
            · exact ok_root_8_3_1_b4
            · exact ok_root_8_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
            · exact ok_root_8_3_1_b6
            · exact ok_root_8_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_8_3_1_b8
            · exact ok_root_8_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5147)
            · exact ok_root_8_3_1_b10
            · exact ok_root_8_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_8_3_1_b12
            · exact ok_root_8_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5237)
            · exact ok_root_8_3_1_b14
            · exact ok_root_8_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5257)
            · exact ok_root_8_3_1_b16
            · exact ok_root_8_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
            · exact ok_root_8_3_1_b18
            · exact ok_root_8_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5492)
            · exact ok_root_8_3_1_b20
            · exact ok_root_8_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5868)
            · exact ok_root_8_3_1_b22
            · exact ok_root_8_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
            · exact ok_root_8_3_1_b24
            · exact ok_root_8_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6144)
            · exact ok_root_8_3_1_b26
            · exact ok_root_8_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_8_3_1_b28
            · exact ok_root_8_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6922)
            · exact ok_root_8_3_1_b30
            · exact ok_root_8_3_1_b31

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix6923 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix6924 = some suffix6938 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix371 = some suffix6938 := by
  have h12 : allH [] run_root_8_3 suffix6938 = some suffix6938 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

private noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_3 T3_8 T4_4 v

private theorem ok_root_8_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.l suffix6939 = some suffix6940 := by decide +kernel

private theorem ok_root_8_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_0.r suffix6940 = some suffix6947 := by decide +kernel

private theorem ok_root_8_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.l suffix6947 = some suffix6947 := by decide +kernel

private theorem ok_root_8_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_0.r suffix6947 = some suffix6947 := by decide +kernel

private theorem ok_root_8_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.l suffix6947 = some suffix6948 := by decide +kernel

private theorem ok_root_8_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_0.r suffix6948 = some suffix6991 := by decide +kernel

private theorem ok_root_8_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.l suffix6991 = some suffix6991 := by decide +kernel

private theorem ok_root_8_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_0.r suffix6991 = some suffix6992 := by decide +kernel

private theorem ok_root_8_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.l suffix6992 = some suffix6992 := by decide +kernel

private theorem ok_root_8_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_0.r suffix6992 = some suffix6996 := by decide +kernel

private theorem ok_root_8_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.l suffix6996 = some suffix6996 := by decide +kernel

private theorem ok_root_8_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_0.r suffix6996 = some suffix6996 := by decide +kernel

private theorem ok_root_8_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.l suffix6996 = some suffix6997 := by decide +kernel

private theorem ok_root_8_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_0.r suffix6997 = some suffix7041 := by decide +kernel

private theorem ok_root_8_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.l suffix7041 = some suffix7041 := by decide +kernel

private theorem ok_root_8_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_0.r suffix7041 = some suffix7042 := by decide +kernel

private theorem ok_root_8_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.l suffix7042 = some suffix7043 := by decide +kernel

private theorem ok_root_8_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_0.r suffix7043 = some suffix7066 := by decide +kernel

private theorem ok_root_8_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.l suffix7066 = some suffix7066 := by decide +kernel

private theorem ok_root_8_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_0.r suffix7066 = some suffix7066 := by decide +kernel

private theorem ok_root_8_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.l suffix7066 = some suffix7067 := by decide +kernel

private theorem ok_root_8_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_0.r suffix7067 = some suffix7190 := by decide +kernel

private theorem ok_root_8_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.l suffix7190 = some suffix7190 := by decide +kernel

private theorem ok_root_8_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_0.r suffix7190 = some suffix7191 := by decide +kernel

private theorem ok_root_8_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.l suffix7191 = some suffix7192 := by decide +kernel

private theorem ok_root_8_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_0.r suffix7192 = some suffix7205 := by decide +kernel

private theorem ok_root_8_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.l suffix7205 = some suffix7205 := by decide +kernel

private theorem ok_root_8_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_0.r suffix7205 = some suffix7205 := by decide +kernel

private theorem ok_root_8_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.l suffix7205 = some suffix7214 := by decide +kernel

private theorem ok_root_8_4_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l suffix7215 = some suffix7216 := by decide +kernel

private theorem ok_root_8_4_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r suffix7216 = some suffix7249 := by decide +kernel

private theorem ok_root_8_4_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l suffix7249 = some suffix7250 := by decide +kernel

private theorem ok_root_8_4_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r suffix7250 = some suffix7251 := by decide +kernel

private theorem ok_root_8_4_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l suffix7251 = some suffix7252 := by decide +kernel

private theorem ok_root_8_4_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r suffix7252 = some suffix7285 := by decide +kernel

private theorem ok_root_8_4_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l suffix7285 = some suffix7286 := by decide +kernel

private theorem ok_root_8_4_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r suffix7286 = some suffix7287 := by decide +kernel

private theorem ok_root_8_4_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l suffix7287 = some suffix7288 := by decide +kernel

private theorem ok_root_8_4_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r suffix7288 = some suffix7319 := by decide +kernel

private theorem ok_root_8_4_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l suffix7319 = some suffix7319 := by decide +kernel

private theorem ok_root_8_4_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r suffix7319 = some suffix7320 := by decide +kernel

private theorem ok_root_8_4_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l suffix7320 = some suffix7321 := by decide +kernel

private theorem ok_root_8_4_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r suffix7321 = some suffix7354 := by decide +kernel

private theorem ok_root_8_4_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l suffix7354 = some suffix7355 := by decide +kernel

private theorem ok_root_8_4_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r suffix7355 = some suffix7356 := by decide +kernel

private theorem ok_root_8_4_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.l suffix7356 = some suffix7357 := by decide +kernel

private theorem ok_root_8_4_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_0.r.r suffix7357 = some suffix7390 := by decide +kernel

private theorem ok_root_8_4_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.l suffix7390 = some suffix7391 := by decide +kernel

private theorem ok_root_8_4_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_0.r.r suffix7391 = some suffix7392 := by decide +kernel

private theorem ok_root_8_4_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.l suffix7392 = some suffix7393 := by decide +kernel

private theorem ok_root_8_4_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_0.r.r suffix7393 = some suffix7426 := by decide +kernel

private theorem ok_root_8_4_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.l suffix7426 = some suffix7427 := by decide +kernel

private theorem ok_root_8_4_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_0.r.r suffix7427 = some suffix7428 := by decide +kernel

private theorem ok_root_8_4_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.l suffix7428 = some suffix7429 := by decide +kernel

private theorem ok_root_8_4_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_0.r.r suffix7429 = some suffix7462 := by decide +kernel

private theorem ok_root_8_4_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.l suffix7462 = some suffix7463 := by decide +kernel

private theorem ok_root_8_4_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_0.r.r suffix7463 = some suffix7464 := by decide +kernel

private theorem ok_root_8_4_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.l suffix7464 = some suffix7497 := by decide +kernel

private theorem ok_root_8_4_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_0.r.r suffix7497 = some suffix7530 := by decide +kernel

private theorem ok_root_8_4_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.l suffix7530 = some suffix7531 := by decide +kernel

private theorem ok_root_8_4_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_0.r.r suffix7531 = some suffix7532 := by decide +kernel

private theorem ok_root_8_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.r suffix7214 = some suffix7532 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_4.l T5_0.r suffix7215 = some suffix7532
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7287)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7216)
            · exact ok_root_8_4_0_b29_b0
            · exact ok_root_8_4_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
            · exact ok_root_8_4_0_b29_b2
            · exact ok_root_8_4_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7252)
            · exact ok_root_8_4_0_b29_b4
            · exact ok_root_8_4_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7286)
            · exact ok_root_8_4_0_b29_b6
            · exact ok_root_8_4_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7288)
            · exact ok_root_8_4_0_b29_b8
            · exact ok_root_8_4_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
            · exact ok_root_8_4_0_b29_b10
            · exact ok_root_8_4_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_8_4_0_b29_b12
            · exact ok_root_8_4_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
            · exact ok_root_8_4_0_b29_b14
            · exact ok_root_8_4_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_8_4_0_b29_b16
            · exact ok_root_8_4_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7391)
            · exact ok_root_8_4_0_b29_b18
            · exact ok_root_8_4_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7393)
            · exact ok_root_8_4_0_b29_b20
            · exact ok_root_8_4_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
            · exact ok_root_8_4_0_b29_b22
            · exact ok_root_8_4_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_8_4_0_b29_b24
            · exact ok_root_8_4_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7463)
            · exact ok_root_8_4_0_b29_b26
            · exact ok_root_8_4_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7497)
            · exact ok_root_8_4_0_b29_b28
            · exact ok_root_8_4_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7531)
            · exact ok_root_8_4_0_b29_b30
            · exact ok_root_8_4_0_b29_b31

private theorem ok_root_8_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.l suffix7532 = some suffix7532 := by decide +kernel

private theorem ok_root_8_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_0.r suffix7532 = some suffix7533 := by decide +kernel

private theorem ok_root_8_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_4.v).add T5_0.v) T1_0 T2_3 T3_8 T4_4 T5_0 suffix6938 = some suffix7533 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_4 T5_0 suffix6939 = some suffix7533
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
            · exact ok_root_8_4_0_b0
            · exact ok_root_8_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_8_4_0_b2
            · exact ok_root_8_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
            · exact ok_root_8_4_0_b4
            · exact ok_root_8_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6991)
            · exact ok_root_8_4_0_b6
            · exact ok_root_8_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
            · exact ok_root_8_4_0_b8
            · exact ok_root_8_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_8_4_0_b10
            · exact ok_root_8_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
            · exact ok_root_8_4_0_b12
            · exact ok_root_8_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7041)
            · exact ok_root_8_4_0_b14
            · exact ok_root_8_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
            · exact ok_root_8_4_0_b16
            · exact ok_root_8_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7066)
            · exact ok_root_8_4_0_b18
            · exact ok_root_8_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
            · exact ok_root_8_4_0_b20
            · exact ok_root_8_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
            · exact ok_root_8_4_0_b22
            · exact ok_root_8_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7192)
            · exact ok_root_8_4_0_b24
            · exact ok_root_8_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
            · exact ok_root_8_4_0_b26
            · exact ok_root_8_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
            · exact ok_root_8_4_0_b28
            · exact ok_root_8_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_8_4_0_b30
            · exact ok_root_8_4_0_b31

private theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.l suffix7534 = some suffix7555 := by decide +kernel

private theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_4.l T5_1.r suffix7555 = some suffix7556 := by decide +kernel

private theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_1.l suffix7556 = some suffix7557 := by decide +kernel

private theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.l T4_4.r T5_1.r suffix7557 = some suffix7558 := by decide +kernel

private theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_1.l suffix7558 = some suffix7676 := by decide +kernel

private theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_4.l T5_1.r suffix7676 = some suffix7681 := by decide +kernel

private theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_1.l suffix7681 = some suffix7684 := by decide +kernel

private theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_8.r T4_4.r T5_1.r suffix7684 = some suffix7685 := by decide +kernel

private theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_1.l suffix7685 = some suffix7690 := by decide +kernel

private theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_4.l T5_1.r suffix7690 = some suffix7691 := by decide +kernel

private theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_1.l suffix7691 = some suffix7691 := by decide +kernel

private theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.l T4_4.r T5_1.r suffix7691 = some suffix7691 := by decide +kernel

private theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_1.l suffix7691 = some suffix7900 := by decide +kernel

private theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_4.l T5_1.r suffix7900 = some suffix7907 := by decide +kernel

private theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_1.l suffix7907 = some suffix7912 := by decide +kernel

private theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_8.r T4_4.r T5_1.r suffix7912 = some suffix7914 := by decide +kernel

private theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_1.l suffix7914 = some suffix7979 := by decide +kernel

private theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_4.l T5_1.r suffix7979 = some suffix7982 := by decide +kernel

private theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_1.l suffix7982 = some suffix7983 := by decide +kernel

private theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.l T4_4.r T5_1.r suffix7983 = some suffix7984 := by decide +kernel

private theorem ok_root_8_4_1_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix7985 = some suffix7996 := by decide +kernel

private theorem ok_root_8_4_1_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_8_4_1_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix7997 = some suffix7998 := by decide +kernel

private theorem ok_root_8_4_1_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix7998 = some suffix7999 := by decide +kernel

private theorem ok_root_8_4_1_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix7999 = some suffix8006 := by decide +kernel

private theorem ok_root_8_4_1_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix8006 = some suffix8007 := by decide +kernel

private theorem ok_root_8_4_1_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix8007 = some suffix8008 := by decide +kernel

private theorem ok_root_8_4_1_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix8008 = some suffix8009 := by decide +kernel

private theorem ok_root_8_4_1_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix8009 = some suffix8042 := by decide +kernel

private theorem ok_root_8_4_1_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix8042 = some suffix8072 := by decide +kernel

private theorem ok_root_8_4_1_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix8072 = some suffix8084 := by decide +kernel

private theorem ok_root_8_4_1_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix8084 = some suffix8093 := by decide +kernel

private theorem ok_root_8_4_1_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix8093 = some suffix8126 := by decide +kernel

private theorem ok_root_8_4_1_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix8126 = some suffix8153 := by decide +kernel

private theorem ok_root_8_4_1_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix8153 = some suffix8173 := by decide +kernel

private theorem ok_root_8_4_1_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix8173 = some suffix8192 := by decide +kernel

private theorem ok_root_8_4_1_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix8192 = some suffix8193 := by decide +kernel

private theorem ok_root_8_4_1_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix8193 = some suffix8194 := by decide +kernel

private theorem ok_root_8_4_1_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_4_1_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix8194 = some suffix8194 := by decide +kernel

private theorem ok_root_8_4_1_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix8194 = some suffix8195 := by decide +kernel

private theorem ok_root_8_4_1_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix8195 = some suffix8196 := by decide +kernel

private theorem ok_root_8_4_1_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix8196 = some suffix8197 := by decide +kernel

private theorem ok_root_8_4_1_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix8197 = some suffix8197 := by decide +kernel

private theorem ok_root_8_4_1_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix8197 = some suffix8228 := by decide +kernel

private theorem ok_root_8_4_1_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix8228 = some suffix8250 := by decide +kernel

private theorem ok_root_8_4_1_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix8250 = some suffix8251 := by decide +kernel

private theorem ok_root_8_4_1_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix8251 = some suffix8256 := by decide +kernel

private theorem ok_root_8_4_1_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix8256 = some suffix8289 := by decide +kernel

private theorem ok_root_8_4_1_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix8289 = some suffix8312 := by decide +kernel

private theorem ok_root_8_4_1_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix8312 = some suffix8331 := by decide +kernel

private theorem ok_root_8_4_1_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix8331 = some suffix8345 := by decide +kernel

private theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_1.l suffix7984 = some suffix8345 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.r T4_4.l T5_1.l suffix7985 = some suffix8345
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8009)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_8_4_1_b20_b0
            · exact ok_root_8_4_1_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_8_4_1_b20_b2
            · exact ok_root_8_4_1_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8006)
            · exact ok_root_8_4_1_b20_b4
            · exact ok_root_8_4_1_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8008)
            · exact ok_root_8_4_1_b20_b6
            · exact ok_root_8_4_1_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8042)
            · exact ok_root_8_4_1_b20_b8
            · exact ok_root_8_4_1_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
            · exact ok_root_8_4_1_b20_b10
            · exact ok_root_8_4_1_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8126)
            · exact ok_root_8_4_1_b20_b12
            · exact ok_root_8_4_1_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_8_4_1_b20_b14
            · exact ok_root_8_4_1_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8193)
            · exact ok_root_8_4_1_b20_b16
            · exact ok_root_8_4_1_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_4_1_b20_b18
            · exact ok_root_8_4_1_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
            · exact ok_root_8_4_1_b20_b20
            · exact ok_root_8_4_1_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
            · exact ok_root_8_4_1_b20_b22
            · exact ok_root_8_4_1_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_8_4_1_b20_b24
            · exact ok_root_8_4_1_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
            · exact ok_root_8_4_1_b20_b26
            · exact ok_root_8_4_1_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8289)
            · exact ok_root_8_4_1_b20_b28
            · exact ok_root_8_4_1_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8331)
            · exact ok_root_8_4_1_b20_b30
            · exact ok_root_8_4_1_b20_b31

private theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_4.l T5_1.r suffix8345 = some suffix8354 := by decide +kernel

private theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_1.l suffix8354 = some suffix8360 := by decide +kernel

private theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_8.r T4_4.r T5_1.r suffix8360 = some suffix8363 := by decide +kernel

private theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_1.l suffix8363 = some suffix8432 := by decide +kernel

private theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_4.l T5_1.r suffix8432 = some suffix8436 := by decide +kernel

private theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_1.l suffix8436 = some suffix8437 := by decide +kernel

private theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.l T4_4.r T5_1.r suffix8437 = some suffix8438 := by decide +kernel

private theorem ok_root_8_4_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix8439 = some suffix8472 := by decide +kernel

private theorem ok_root_8_4_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix8472 = some suffix8503 := by decide +kernel

private theorem ok_root_8_4_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix8503 = some suffix8526 := by decide +kernel

private theorem ok_root_8_4_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix8526 = some suffix8547 := by decide +kernel

private theorem ok_root_8_4_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix8547 = some suffix8580 := by decide +kernel

private theorem ok_root_8_4_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix8580 = some suffix8613 := by decide +kernel

private theorem ok_root_8_4_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix8613 = some suffix8646 := by decide +kernel

private theorem ok_root_8_4_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix8646 = some suffix8679 := by decide +kernel

private theorem ok_root_8_4_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix8679 = some suffix8710 := by decide +kernel

private theorem ok_root_8_4_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix8710 = some suffix8731 := by decide +kernel

private theorem ok_root_8_4_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix8731 = some suffix8732 := by decide +kernel

private theorem ok_root_8_4_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix8732 = some suffix8733 := by decide +kernel

private theorem ok_root_8_4_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix8733 = some suffix8766 := by decide +kernel

private theorem ok_root_8_4_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix8766 = some suffix8799 := by decide +kernel

private theorem ok_root_8_4_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix8799 = some suffix8832 := by decide +kernel

private theorem ok_root_8_4_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix8832 = some suffix8864 := by decide +kernel

private theorem ok_root_8_4_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.l suffix8864 = some suffix8897 := by decide +kernel

private theorem ok_root_8_4_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.l T5_1.l.r suffix8897 = some suffix8930 := by decide +kernel

private theorem ok_root_8_4_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.l suffix8930 = some suffix8931 := by decide +kernel

private theorem ok_root_8_4_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.l T4_4.l.r T5_1.l.r suffix8931 = some suffix8954 := by decide +kernel

private theorem ok_root_8_4_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.l suffix8954 = some suffix8987 := by decide +kernel

private theorem ok_root_8_4_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.l T5_1.l.r suffix8987 = some suffix9020 := by decide +kernel

private theorem ok_root_8_4_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.l suffix9020 = some suffix9053 := by decide +kernel

private theorem ok_root_8_4_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_8.r.r T4_4.l.r T5_1.l.r suffix9053 = some suffix9086 := by decide +kernel

private theorem ok_root_8_4_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.l suffix9086 = some suffix9119 := by decide +kernel

private theorem ok_root_8_4_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.l T5_1.l.r suffix9119 = some suffix9152 := by decide +kernel

private theorem ok_root_8_4_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.l suffix9152 = some suffix9153 := by decide +kernel

private theorem ok_root_8_4_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.l T4_4.l.r T5_1.l.r suffix9153 = some suffix9154 := by decide +kernel

private theorem ok_root_8_4_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.l suffix9154 = some suffix9187 := by decide +kernel

private theorem ok_root_8_4_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.l T5_1.l.r suffix9187 = some suffix9220 := by decide +kernel

private theorem ok_root_8_4_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.l suffix9220 = some suffix9253 := by decide +kernel

private theorem ok_root_8_4_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_8.r.r T4_4.l.r T5_1.l.r suffix9253 = some suffix9286 := by decide +kernel

private theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_1.l suffix8438 = some suffix9286 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_8.r T4_4.l T5_1.l suffix8439 = some suffix9286
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
            · exact ok_root_8_4_1_b28_b0
            · exact ok_root_8_4_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8526)
            · exact ok_root_8_4_1_b28_b2
            · exact ok_root_8_4_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_8_4_1_b28_b4
            · exact ok_root_8_4_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_8_4_1_b28_b6
            · exact ok_root_8_4_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8731)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
            · exact ok_root_8_4_1_b28_b8
            · exact ok_root_8_4_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8732)
            · exact ok_root_8_4_1_b28_b10
            · exact ok_root_8_4_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8766)
            · exact ok_root_8_4_1_b28_b12
            · exact ok_root_8_4_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8832)
            · exact ok_root_8_4_1_b28_b14
            · exact ok_root_8_4_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9086)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
            · exact ok_root_8_4_1_b28_b16
            · exact ok_root_8_4_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8931)
            · exact ok_root_8_4_1_b28_b18
            · exact ok_root_8_4_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
            · exact ok_root_8_4_1_b28_b20
            · exact ok_root_8_4_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9053)
            · exact ok_root_8_4_1_b28_b22
            · exact ok_root_8_4_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9119)
            · exact ok_root_8_4_1_b28_b24
            · exact ok_root_8_4_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
            · exact ok_root_8_4_1_b28_b26
            · exact ok_root_8_4_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_8_4_1_b28_b28
            · exact ok_root_8_4_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
            · exact ok_root_8_4_1_b28_b30
            · exact ok_root_8_4_1_b28_b31

private theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.r T4_4.l T5_1.r suffix9286 = some suffix9321 := by decide +kernel

private theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_1.l suffix9321 = some suffix9348 := by decide +kernel

private theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_8.r T4_4.r T5_1.r suffix9348 = some suffix9359 := by decide +kernel

private theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_0 T2_3 T3_8 T4_4 T5_1 suffix7533 = some suffix9359 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_8 T4_4 T5_1 suffix7534 = some suffix9359
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7555)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7557)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7684)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7690)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7979)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8360)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8432)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9286)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9348)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix9359 = some suffix9363 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix9363 = some suffix9364 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix9364 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix9365 = some suffix9365 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix9365 = some suffix9366 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix6938 = some suffix9366 := by
  have h12 : allH [] run_root_8_4 suffix9366 = some suffix9366 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

private theorem ok_root_8_5 : run_root_8 T4_5 suffix9366 = some suffix9370 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix9370 = some suffix9370 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix9370 = some suffix9370 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix9370 = some suffix9370 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix9370 = some suffix9370 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix9370 = some suffix9372 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix9372 = some suffix9372 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix282 = some suffix9372 := by
  have h12 : allH [] run_root_8 suffix9372 = some suffix9372 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add v.v) T1_0 T2_3 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix9372 = some suffix9372 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix9372 = some suffix9372 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix9372 = some suffix9374 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_3 T3_9 T4_3 v

private theorem ok_root_9_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.l T4_3.l T5_0.l suffix9375 = some suffix9375 := by decide +kernel

private theorem ok_root_9_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.l T4_3.l T5_0.r suffix9375 = some suffix9376 := by decide +kernel

private theorem ok_root_9_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.l T4_3.r T5_0.l suffix9376 = some suffix9377 := by decide +kernel

private theorem ok_root_9_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.l T4_3.r T5_0.r suffix9377 = some suffix9382 := by decide +kernel

private theorem ok_root_9_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.r T4_3.l T5_0.l suffix9382 = some suffix9382 := by decide +kernel

private theorem ok_root_9_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.r T4_3.l T5_0.r suffix9382 = some suffix9382 := by decide +kernel

private theorem ok_root_9_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.r T4_3.r T5_0.l suffix9382 = some suffix9382 := by decide +kernel

private theorem ok_root_9_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.r T4_3.r T5_0.r suffix9382 = some suffix9382 := by decide +kernel

private theorem ok_root_9_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.l T4_3.l T5_0.l suffix9382 = some suffix9383 := by decide +kernel

private theorem ok_root_9_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.l T4_3.l T5_0.r suffix9383 = some suffix9384 := by decide +kernel

private theorem ok_root_9_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.l T4_3.r T5_0.l suffix9384 = some suffix9385 := by decide +kernel

private theorem ok_root_9_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.l T4_3.r T5_0.r suffix9385 = some suffix9399 := by decide +kernel

private theorem ok_root_9_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.r T4_3.l T5_0.l suffix9399 = some suffix9399 := by decide +kernel

private theorem ok_root_9_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.r T4_3.l T5_0.r suffix9399 = some suffix9399 := by decide +kernel

private theorem ok_root_9_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.r T4_3.r T5_0.l suffix9399 = some suffix9399 := by decide +kernel

private theorem ok_root_9_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.r T4_3.r T5_0.r suffix9399 = some suffix9400 := by decide +kernel

private theorem ok_root_9_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.l T4_3.l T5_0.l suffix9400 = some suffix9401 := by decide +kernel

private theorem ok_root_9_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.l T4_3.l T5_0.r suffix9401 = some suffix9402 := by decide +kernel

private theorem ok_root_9_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.l T4_3.r T5_0.l suffix9402 = some suffix9403 := by decide +kernel

private theorem ok_root_9_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.l T4_3.r T5_0.r suffix9403 = some suffix9413 := by decide +kernel

private theorem ok_root_9_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.r T4_3.l T5_0.l suffix9413 = some suffix9413 := by decide +kernel

private theorem ok_root_9_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.r T4_3.l T5_0.r suffix9413 = some suffix9413 := by decide +kernel

private theorem ok_root_9_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.r T4_3.r T5_0.l suffix9413 = some suffix9413 := by decide +kernel

private theorem ok_root_9_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.r T4_3.r T5_0.r suffix9413 = some suffix9413 := by decide +kernel

private theorem ok_root_9_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.l T4_3.l T5_0.l suffix9413 = some suffix9418 := by decide +kernel

private theorem ok_root_9_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.l T4_3.l T5_0.r suffix9418 = some suffix9428 := by decide +kernel

private theorem ok_root_9_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.l T4_3.r T5_0.l suffix9428 = some suffix9442 := by decide +kernel

private theorem ok_root_9_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.l T4_3.r T5_0.r suffix9442 = some suffix9698 := by decide +kernel

private theorem ok_root_9_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.r T4_3.l T5_0.l suffix9698 = some suffix9698 := by decide +kernel

private theorem ok_root_9_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.r T4_3.l T5_0.r suffix9698 = some suffix9698 := by decide +kernel

private theorem ok_root_9_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.r T4_3.r T5_0.l suffix9698 = some suffix9699 := by decide +kernel

private theorem ok_root_9_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.r T4_3.r T5_0.r suffix9699 = some suffix9700 := by decide +kernel

private theorem ok_root_9_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add T4_3.v).add T5_0.v) T1_0 T2_3 T3_9 T4_3 T5_0 suffix9374 = some suffix9700 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_9 T4_3 T5_0 suffix9375 = some suffix9700
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
            · exact ok_root_9_3_0_b0
            · exact ok_root_9_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9377)
            · exact ok_root_9_3_0_b2
            · exact ok_root_9_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
            · exact ok_root_9_3_0_b4
            · exact ok_root_9_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
            · exact ok_root_9_3_0_b6
            · exact ok_root_9_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
            · exact ok_root_9_3_0_b8
            · exact ok_root_9_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9385)
            · exact ok_root_9_3_0_b10
            · exact ok_root_9_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
            · exact ok_root_9_3_0_b12
            · exact ok_root_9_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
            · exact ok_root_9_3_0_b14
            · exact ok_root_9_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9401)
            · exact ok_root_9_3_0_b16
            · exact ok_root_9_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
            · exact ok_root_9_3_0_b18
            · exact ok_root_9_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
            · exact ok_root_9_3_0_b20
            · exact ok_root_9_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9413)
            · exact ok_root_9_3_0_b22
            · exact ok_root_9_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9418)
            · exact ok_root_9_3_0_b24
            · exact ok_root_9_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9442)
            · exact ok_root_9_3_0_b26
            · exact ok_root_9_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9698)
            · exact ok_root_9_3_0_b28
            · exact ok_root_9_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9699)
            · exact ok_root_9_3_0_b30
            · exact ok_root_9_3_0_b31

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix9700 = some suffix9884 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix9884 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix9885 = some suffix9885 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix9885 = some suffix9887 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix9374 = some suffix9887 := by
  have h12 : allH [] run_root_9_3 suffix9887 = some suffix9887 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

private noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add T4_4.v).add v.v) T1_0 T2_3 T3_9 T4_4 v

private theorem ok_root_9_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.l T4_4.l T5_0.l suffix9888 = some suffix9889 := by decide +kernel

private theorem ok_root_9_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.l T4_4.l T5_0.r suffix9889 = some suffix9893 := by decide +kernel

private theorem ok_root_9_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.l T4_4.r T5_0.l suffix9893 = some suffix9893 := by decide +kernel

private theorem ok_root_9_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.l T4_4.r T5_0.r suffix9893 = some suffix9894 := by decide +kernel

private theorem ok_root_9_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.r T4_4.l T5_0.l suffix9894 = some suffix9894 := by decide +kernel

private theorem ok_root_9_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.r T4_4.l T5_0.r suffix9894 = some suffix9894 := by decide +kernel

private theorem ok_root_9_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_9.r T4_4.r T5_0.l suffix9894 = some suffix9894 := by decide +kernel

private theorem ok_root_9_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_9.r T4_4.r T5_0.r suffix9894 = some suffix9894 := by decide +kernel

private theorem ok_root_9_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.l T4_4.l T5_0.l suffix9894 = some suffix9895 := by decide +kernel

private theorem ok_root_9_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.l T4_4.l T5_0.r suffix9895 = some suffix9911 := by decide +kernel

private theorem ok_root_9_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.l T4_4.r T5_0.l suffix9911 = some suffix9911 := by decide +kernel

private theorem ok_root_9_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.l T4_4.r T5_0.r suffix9911 = some suffix9912 := by decide +kernel

private theorem ok_root_9_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.r T4_4.l T5_0.l suffix9912 = some suffix9912 := by decide +kernel

private theorem ok_root_9_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.r T4_4.l T5_0.r suffix9912 = some suffix9913 := by decide +kernel

private theorem ok_root_9_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_9.r T4_4.r T5_0.l suffix9913 = some suffix9913 := by decide +kernel

private theorem ok_root_9_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_9.r T4_4.r T5_0.r suffix9913 = some suffix9914 := by decide +kernel

private theorem ok_root_9_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.l T4_4.l T5_0.l suffix9914 = some suffix9915 := by decide +kernel

private theorem ok_root_9_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.l T4_4.l T5_0.r suffix9915 = some suffix9929 := by decide +kernel

private theorem ok_root_9_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.l T4_4.r T5_0.l suffix9929 = some suffix9929 := by decide +kernel

private theorem ok_root_9_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.l T4_4.r T5_0.r suffix9929 = some suffix9930 := by decide +kernel

private theorem ok_root_9_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.r T4_4.l T5_0.l suffix9930 = some suffix9930 := by decide +kernel

private theorem ok_root_9_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.r T4_4.l T5_0.r suffix9930 = some suffix9931 := by decide +kernel

private theorem ok_root_9_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_9.r T4_4.r T5_0.l suffix9931 = some suffix9931 := by decide +kernel

private theorem ok_root_9_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.l T3_9.r T4_4.r T5_0.r suffix9931 = some suffix9931 := by decide +kernel

private theorem ok_root_9_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.l T4_4.l T5_0.l suffix9931 = some suffix9939 := by decide +kernel

private theorem ok_root_9_4_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.l T5_0.r.l suffix9940 = some suffix9941 := by decide +kernel

private theorem ok_root_9_4_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.l T5_0.r.r suffix9941 = some suffix9974 := by decide +kernel

private theorem ok_root_9_4_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.r T5_0.r.l suffix9974 = some suffix9975 := by decide +kernel

private theorem ok_root_9_4_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.r T5_0.r.r suffix9975 = some suffix10000 := by decide +kernel

private theorem ok_root_9_4_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.l T5_0.r.l suffix10000 = some suffix10001 := by decide +kernel

private theorem ok_root_9_4_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.l T5_0.r.r suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_9_4_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.r T5_0.r.l suffix10002 = some suffix10003 := by decide +kernel

private theorem ok_root_9_4_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.r T5_0.r.r suffix10003 = some suffix10004 := by decide +kernel

private theorem ok_root_9_4_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.l T5_0.r.l suffix10004 = some suffix10005 := by decide +kernel

private theorem ok_root_9_4_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.l T5_0.r.r suffix10005 = some suffix10038 := by decide +kernel

private theorem ok_root_9_4_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.r T5_0.r.l suffix10038 = some suffix10039 := by decide +kernel

private theorem ok_root_9_4_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.r T5_0.r.r suffix10039 = some suffix10071 := by decide +kernel

private theorem ok_root_9_4_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.l T5_0.r.l suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_9_4_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.l T5_0.r.r suffix10072 = some suffix10103 := by decide +kernel

private theorem ok_root_9_4_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.r T5_0.r.l suffix10103 = some suffix10104 := by decide +kernel

private theorem ok_root_9_4_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.r T5_0.r.r suffix10104 = some suffix10105 := by decide +kernel

private theorem ok_root_9_4_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.l T5_0.r.l suffix10105 = some suffix10106 := by decide +kernel

private theorem ok_root_9_4_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.l T5_0.r.r suffix10106 = some suffix10139 := by decide +kernel

private theorem ok_root_9_4_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.r T5_0.r.l suffix10139 = some suffix10140 := by decide +kernel

private theorem ok_root_9_4_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.r T5_0.r.r suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_9_4_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.l T5_0.r.l suffix10141 = some suffix10142 := by decide +kernel

private theorem ok_root_9_4_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.l T5_0.r.r suffix10142 = some suffix10143 := by decide +kernel

private theorem ok_root_9_4_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.r T5_0.r.l suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_9_4_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.r T5_0.r.r suffix10144 = some suffix10145 := by decide +kernel

private theorem ok_root_9_4_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.l T5_0.r.l suffix10145 = some suffix10178 := by decide +kernel

private theorem ok_root_9_4_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.l T5_0.r.r suffix10178 = some suffix10211 := by decide +kernel

private theorem ok_root_9_4_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.r T5_0.r.l suffix10211 = some suffix10212 := by decide +kernel

private theorem ok_root_9_4_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.r T5_0.r.r suffix10212 = some suffix10245 := by decide +kernel

private theorem ok_root_9_4_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.l T5_0.r.l suffix10245 = some suffix10246 := by decide +kernel

private theorem ok_root_9_4_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.l T5_0.r.r suffix10246 = some suffix10279 := by decide +kernel

private theorem ok_root_9_4_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.r T5_0.r.l suffix10279 = some suffix10280 := by decide +kernel

private theorem ok_root_9_4_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.r T5_0.r.r suffix10280 = some suffix10313 := by decide +kernel

private theorem ok_root_9_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.l T4_4.l T5_0.r suffix9939 = some suffix10313 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_9.l T4_4.l T5_0.r suffix9940 = some suffix10313
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
            · exact ok_root_9_4_0_b25_b0
            · exact ok_root_9_4_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9975)
            · exact ok_root_9_4_0_b25_b2
            · exact ok_root_9_4_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_9_4_0_b25_b4
            · exact ok_root_9_4_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10003)
            · exact ok_root_9_4_0_b25_b6
            · exact ok_root_9_4_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
            · exact ok_root_9_4_0_b25_b8
            · exact ok_root_9_4_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_9_4_0_b25_b10
            · exact ok_root_9_4_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
            · exact ok_root_9_4_0_b25_b12
            · exact ok_root_9_4_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10104)
            · exact ok_root_9_4_0_b25_b14
            · exact ok_root_9_4_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10145)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_9_4_0_b25_b16
            · exact ok_root_9_4_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_9_4_0_b25_b18
            · exact ok_root_9_4_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
            · exact ok_root_9_4_0_b25_b20
            · exact ok_root_9_4_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
            · exact ok_root_9_4_0_b25_b22
            · exact ok_root_9_4_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
            · exact ok_root_9_4_0_b25_b24
            · exact ok_root_9_4_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
            · exact ok_root_9_4_0_b25_b26
            · exact ok_root_9_4_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
            · exact ok_root_9_4_0_b25_b28
            · exact ok_root_9_4_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
            · exact ok_root_9_4_0_b25_b30
            · exact ok_root_9_4_0_b25_b31

private theorem ok_root_9_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.l T4_4.r T5_0.l suffix10313 = some suffix10314 := by decide +kernel

private theorem ok_root_9_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.l T4_4.r T5_0.r suffix10314 = some suffix10326 := by decide +kernel

private theorem ok_root_9_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.r T4_4.l T5_0.l suffix10326 = some suffix10327 := by decide +kernel

private theorem ok_root_9_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.r T4_4.l T5_0.r suffix10327 = some suffix10339 := by decide +kernel

private theorem ok_root_9_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_3.r T3_9.r T4_4.r T5_0.l suffix10339 = some suffix10339 := by decide +kernel

private theorem ok_root_9_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_3.r T3_9.r T4_4.r T5_0.r suffix10339 = some suffix10340 := by decide +kernel

private theorem ok_root_9_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add T4_4.v).add T5_0.v) T1_0 T2_3 T3_9 T4_4 T5_0 suffix9887 = some suffix10340 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_9 T4_4 T5_0 suffix9888 = some suffix10340
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9914)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9889)
            · exact ok_root_9_4_0_b0
            · exact ok_root_9_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9893)
            · exact ok_root_9_4_0_b2
            · exact ok_root_9_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9894)
            · exact ok_root_9_4_0_b4
            · exact ok_root_9_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9894)
            · exact ok_root_9_4_0_b6
            · exact ok_root_9_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9895)
            · exact ok_root_9_4_0_b8
            · exact ok_root_9_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_9_4_0_b10
            · exact ok_root_9_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
            · exact ok_root_9_4_0_b12
            · exact ok_root_9_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
            · exact ok_root_9_4_0_b14
            · exact ok_root_9_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9915)
            · exact ok_root_9_4_0_b16
            · exact ok_root_9_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_9_4_0_b18
            · exact ok_root_9_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
            · exact ok_root_9_4_0_b20
            · exact ok_root_9_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_9_4_0_b22
            · exact ok_root_9_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_9_4_0_b24
            · exact ok_root_9_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_9_4_0_b26
            · exact ok_root_9_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
            · exact ok_root_9_4_0_b28
            · exact ok_root_9_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
            · exact ok_root_9_4_0_b30
            · exact ok_root_9_4_0_b31

private theorem ok_root_9_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_9.l T4_4.l T5_1.l suffix10341 = some suffix10354 := by decide +kernel

private theorem ok_root_9_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_9.l T4_4.l T5_1.r suffix10354 = some suffix10356 := by decide +kernel

private theorem ok_root_9_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_9.l T4_4.r T5_1.l suffix10356 = some suffix10359 := by decide +kernel

private theorem ok_root_9_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_9.l T4_4.r T5_1.r suffix10359 = some suffix10360 := by decide +kernel

private theorem ok_root_9_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.l T3_9.r T4_4.l T5_1.l suffix10360 = some suffix10360 := by decide +kernel

private theorem ok_root_9_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.l T3_9.r T4_4.l T5_1.r suffix10360 = some suffix10360 := by decide +kernel

private theorem ok_root_9_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.l T3_9.r T4_4.r T5_1.l suffix10360 = some suffix10360 := by decide +kernel

private theorem ok_root_9_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.l T3_9.r T4_4.r T5_1.r suffix10360 = some suffix10360 := by decide +kernel

private theorem ok_root_9_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_9.l T4_4.l T5_1.l suffix10360 = some suffix10510 := by decide +kernel

private theorem ok_root_9_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_9.l T4_4.l T5_1.r suffix10510 = some suffix10516 := by decide +kernel

private theorem ok_root_9_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_9.l T4_4.r T5_1.l suffix10516 = some suffix10525 := by decide +kernel

private theorem ok_root_9_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_9.l T4_4.r T5_1.r suffix10525 = some suffix10529 := by decide +kernel

private theorem ok_root_9_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.l T2_3.r T3_9.r T4_4.l T5_1.l suffix10529 = some suffix10533 := by decide +kernel

private theorem ok_root_9_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.l T2_3.r T3_9.r T4_4.l T5_1.r suffix10533 = some suffix10533 := by decide +kernel

private theorem ok_root_9_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.l T2_3.r T3_9.r T4_4.r T5_1.l suffix10533 = some suffix10534 := by decide +kernel

private theorem ok_root_9_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.l T2_3.r T3_9.r T4_4.r T5_1.r suffix10534 = some suffix10535 := by decide +kernel

private theorem ok_root_9_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_9.l T4_4.l T5_1.l suffix10535 = some suffix10659 := by decide +kernel

private theorem ok_root_9_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_9.l T4_4.l T5_1.r suffix10659 = some suffix10664 := by decide +kernel

private theorem ok_root_9_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_9.l T4_4.r T5_1.l suffix10664 = some suffix10673 := by decide +kernel

private theorem ok_root_9_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_9.l T4_4.r T5_1.r suffix10673 = some suffix10676 := by decide +kernel

private theorem ok_root_9_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.l T3_9.r T4_4.l T5_1.l suffix10676 = some suffix10677 := by decide +kernel

private theorem ok_root_9_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.l T3_9.r T4_4.l T5_1.r suffix10677 = some suffix10677 := by decide +kernel

private theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.l T3_9.r T4_4.r T5_1.l suffix10677 = some suffix10678 := by decide +kernel

private theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.l T3_9.r T4_4.r T5_1.r suffix10678 = some suffix10679 := by decide +kernel

private theorem ok_root_9_4_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix10680 = some suffix10713 := by decide +kernel

private theorem ok_root_9_4_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix10713 = some suffix10742 := by decide +kernel

private theorem ok_root_9_4_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix10742 = some suffix10775 := by decide +kernel

private theorem ok_root_9_4_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix10775 = some suffix10808 := by decide +kernel

private theorem ok_root_9_4_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix10808 = some suffix10829 := by decide +kernel

private theorem ok_root_9_4_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix10829 = some suffix10834 := by decide +kernel

private theorem ok_root_9_4_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix10834 = some suffix10857 := by decide +kernel

private theorem ok_root_9_4_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix10857 = some suffix10874 := by decide +kernel

private theorem ok_root_9_4_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix10874 = some suffix10907 := by decide +kernel

private theorem ok_root_9_4_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix10907 = some suffix10938 := by decide +kernel

private theorem ok_root_9_4_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix10938 = some suffix10971 := by decide +kernel

private theorem ok_root_9_4_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix10971 = some suffix11004 := by decide +kernel

private theorem ok_root_9_4_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix11004 = some suffix11035 := by decide +kernel

private theorem ok_root_9_4_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix11035 = some suffix11046 := by decide +kernel

private theorem ok_root_9_4_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix11046 = some suffix11079 := by decide +kernel

private theorem ok_root_9_4_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix11079 = some suffix11110 := by decide +kernel

private theorem ok_root_9_4_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix11110 = some suffix11143 := by decide +kernel

private theorem ok_root_9_4_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix11143 = some suffix11176 := by decide +kernel

private theorem ok_root_9_4_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix11176 = some suffix11209 := by decide +kernel

private theorem ok_root_9_4_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix11209 = some suffix11242 := by decide +kernel

private theorem ok_root_9_4_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix11242 = some suffix11267 := by decide +kernel

private theorem ok_root_9_4_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix11267 = some suffix11268 := by decide +kernel

private theorem ok_root_9_4_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix11268 = some suffix11293 := by decide +kernel

private theorem ok_root_9_4_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix11293 = some suffix11318 := by decide +kernel

private theorem ok_root_9_4_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix11318 = some suffix11351 := by decide +kernel

private theorem ok_root_9_4_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix11351 = some suffix11384 := by decide +kernel

private theorem ok_root_9_4_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix11384 = some suffix11417 := by decide +kernel

private theorem ok_root_9_4_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix11417 = some suffix11450 := by decide +kernel

private theorem ok_root_9_4_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix11450 = some suffix11483 := by decide +kernel

private theorem ok_root_9_4_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix11483 = some suffix11512 := by decide +kernel

private theorem ok_root_9_4_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix11512 = some suffix11545 := by decide +kernel

private theorem ok_root_9_4_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix11545 = some suffix11578 := by decide +kernel

private theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_9.l T4_4.l T5_1.l suffix10679 = some suffix11578 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_9.l T4_4.l T5_1.l suffix10680 = some suffix11578
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10713)
            · exact ok_root_9_4_1_b24_b0
            · exact ok_root_9_4_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10775)
            · exact ok_root_9_4_1_b24_b2
            · exact ok_root_9_4_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_9_4_1_b24_b4
            · exact ok_root_9_4_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10857)
            · exact ok_root_9_4_1_b24_b6
            · exact ok_root_9_4_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11004)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10907)
            · exact ok_root_9_4_1_b24_b8
            · exact ok_root_9_4_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10971)
            · exact ok_root_9_4_1_b24_b10
            · exact ok_root_9_4_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11035)
            · exact ok_root_9_4_1_b24_b12
            · exact ok_root_9_4_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11079)
            · exact ok_root_9_4_1_b24_b14
            · exact ok_root_9_4_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11143)
            · exact ok_root_9_4_1_b24_b16
            · exact ok_root_9_4_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
            · exact ok_root_9_4_1_b24_b18
            · exact ok_root_9_4_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11267)
            · exact ok_root_9_4_1_b24_b20
            · exact ok_root_9_4_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
            · exact ok_root_9_4_1_b24_b22
            · exact ok_root_9_4_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_9_4_1_b24_b24
            · exact ok_root_9_4_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11417)
            · exact ok_root_9_4_1_b24_b26
            · exact ok_root_9_4_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11483)
            · exact ok_root_9_4_1_b24_b28
            · exact ok_root_9_4_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11545)
            · exact ok_root_9_4_1_b24_b30
            · exact ok_root_9_4_1_b24_b31

private theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_9.l T4_4.l T5_1.r suffix11578 = some suffix11720 := by decide +kernel

private theorem ok_root_9_4_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.r.l T5_1.l.l suffix11721 = some suffix11735 := by decide +kernel

private theorem ok_root_9_4_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.r.l T5_1.l.r suffix11735 = some suffix11754 := by decide +kernel

private theorem ok_root_9_4_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.r.r T5_1.l.l suffix11754 = some suffix11754 := by decide +kernel

private theorem ok_root_9_4_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.l T4_4.r.r T5_1.l.r suffix11754 = some suffix11755 := by decide +kernel

private theorem ok_root_9_4_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.r.l T5_1.l.l suffix11755 = some suffix11760 := by decide +kernel

private theorem ok_root_9_4_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.r.l T5_1.l.r suffix11760 = some suffix11770 := by decide +kernel

private theorem ok_root_9_4_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.r.r T5_1.l.l suffix11770 = some suffix11770 := by decide +kernel

private theorem ok_root_9_4_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.l T3_9.l.r T4_4.r.r T5_1.l.r suffix11770 = some suffix11771 := by decide +kernel

private theorem ok_root_9_4_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.r.l T5_1.l.l suffix11771 = some suffix11794 := by decide +kernel

private theorem ok_root_9_4_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.r.l T5_1.l.r suffix11794 = some suffix11821 := by decide +kernel

private theorem ok_root_9_4_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.r.r T5_1.l.l suffix11821 = some suffix11822 := by decide +kernel

private theorem ok_root_9_4_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.l T4_4.r.r T5_1.l.r suffix11822 = some suffix11823 := by decide +kernel

private theorem ok_root_9_4_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.r.l T5_1.l.l suffix11823 = some suffix11847 := by decide +kernel

private theorem ok_root_9_4_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.r.l T5_1.l.r suffix11847 = some suffix11876 := by decide +kernel

private theorem ok_root_9_4_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.r.r T5_1.l.l suffix11876 = some suffix11877 := by decide +kernel

private theorem ok_root_9_4_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.l T2_3.r.r T3_9.l.r T4_4.r.r T5_1.l.r suffix11877 = some suffix11878 := by decide +kernel

private theorem ok_root_9_4_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.r.l T5_1.l.l suffix11878 = some suffix11879 := by decide +kernel

private theorem ok_root_9_4_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.r.l T5_1.l.r suffix11879 = some suffix11904 := by decide +kernel

private theorem ok_root_9_4_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.r.r T5_1.l.l suffix11904 = some suffix11905 := by decide +kernel

private theorem ok_root_9_4_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.l T4_4.r.r T5_1.l.r suffix11905 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.r.l T5_1.l.l suffix11906 = some suffix11907 := by decide +kernel

private theorem ok_root_9_4_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.r.l T5_1.l.r suffix11907 = some suffix11924 := by decide +kernel

private theorem ok_root_9_4_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.r.r T5_1.l.l suffix11924 = some suffix11925 := by decide +kernel

private theorem ok_root_9_4_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.l T3_9.l.r T4_4.r.r T5_1.l.r suffix11925 = some suffix11926 := by decide +kernel

private theorem ok_root_9_4_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.r.l T5_1.l.l suffix11926 = some suffix11959 := by decide +kernel

private theorem ok_root_9_4_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.r.l T5_1.l.r suffix11959 = some suffix11992 := by decide +kernel

private theorem ok_root_9_4_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.r.r T5_1.l.l suffix11992 = some suffix11993 := by decide +kernel

private theorem ok_root_9_4_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.l T4_4.r.r T5_1.l.r suffix11993 = some suffix11994 := by decide +kernel

private theorem ok_root_9_4_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.r.l T5_1.l.l suffix11994 = some suffix12027 := by decide +kernel

private theorem ok_root_9_4_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.r.l T5_1.l.r suffix12027 = some suffix12060 := by decide +kernel

private theorem ok_root_9_4_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.r.r T5_1.l.l suffix12060 = some suffix12061 := by decide +kernel

private theorem ok_root_9_4_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.r.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_0.r.r T2_3.r.r T3_9.l.r T4_4.r.r T5_1.l.r suffix12061 = some suffix12062 := by decide +kernel

private theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_9.l T4_4.r T5_1.l suffix11720 = some suffix12062 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.r T3_9.l T4_4.r T5_1.l suffix11721 = some suffix12062
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11878)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
            · exact ok_root_9_4_1_b26_b0
            · exact ok_root_9_4_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11754)
            · exact ok_root_9_4_1_b26_b2
            · exact ok_root_9_4_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11760)
            · exact ok_root_9_4_1_b26_b4
            · exact ok_root_9_4_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11770)
            · exact ok_root_9_4_1_b26_b6
            · exact ok_root_9_4_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11794)
            · exact ok_root_9_4_1_b26_b8
            · exact ok_root_9_4_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11822)
            · exact ok_root_9_4_1_b26_b10
            · exact ok_root_9_4_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
            · exact ok_root_9_4_1_b26_b12
            · exact ok_root_9_4_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
            · exact ok_root_9_4_1_b26_b14
            · exact ok_root_9_4_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11926)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
            · exact ok_root_9_4_1_b26_b16
            · exact ok_root_9_4_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
            · exact ok_root_9_4_1_b26_b18
            · exact ok_root_9_4_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
            · exact ok_root_9_4_1_b26_b20
            · exact ok_root_9_4_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11925)
            · exact ok_root_9_4_1_b26_b22
            · exact ok_root_9_4_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11959)
            · exact ok_root_9_4_1_b26_b24
            · exact ok_root_9_4_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11993)
            · exact ok_root_9_4_1_b26_b26
            · exact ok_root_9_4_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12027)
            · exact ok_root_9_4_1_b26_b28
            · exact ok_root_9_4_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12061)
            · exact ok_root_9_4_1_b26_b30
            · exact ok_root_9_4_1_b26_b31

private theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_9.l T4_4.r T5_1.r suffix12062 = some suffix12184 := by decide +kernel

private theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_0.r T2_3.r T3_9.r T4_4.l T5_1.l suffix12184 = some suffix12227 := by decide +kernel

private theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_0.r T2_3.r T3_9.r T4_4.l T5_1.r suffix12227 = some suffix12229 := by decide +kernel

private theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_0.r T2_3.r T3_9.r T4_4.r T5_1.l suffix12229 = some suffix12277 := by decide +kernel

private theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_0.r T2_3.r T3_9.r T4_4.r T5_1.r suffix12277 = some suffix12297 := by decide +kernel

private theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_0 T2_3 T3_9 T4_4 T5_1 suffix10340 = some suffix12297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_3 T3_9 T4_4 T5_1 suffix10341 = some suffix12297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10535)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10354)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10359)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10529)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10525)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10533)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10679)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10659)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10673)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10677)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11578)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12062)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12227)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12277)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix12297 = some suffix12303 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix12303 = some suffix12304 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix12304 = some suffix12305 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix12305 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix12306 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix12306 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix12306 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix12306 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix12306 = some suffix12306 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix12306 = some suffix12307 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix9887 = some suffix12307 := by
  have h12 : allH [] run_root_9_4 suffix12307 = some suffix12307 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

private theorem ok_root_9_5 : run_root_9 T4_5 suffix12307 = some suffix12324 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix12324 = some suffix12326 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix12326 = some suffix12328 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix12328 = some suffix12331 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12331 = some suffix12337 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12337 = some suffix12357 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12357 = some suffix12359 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix9372 = some suffix12359 := by
  have h12 : allH [] run_root_9 suffix12359 = some suffix12359 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12359 = some suffix12412 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12412 = some suffix12432 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_3.v) T1_0 T2_3 L3 L4 L5 suffix0 = some suffix12432 := by
  have h12 : allH [] run_root suffix12432 = some suffix12432 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_3 L3 L4 L5 hs_0_3 = true := by
  rw [Replay00_03.original]
  exact Replay00_03.checked
#print axioms sub2_0_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
