import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_3.v).add v.v) T1_6 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix6 = some suffix209 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add v.v) T1_6 T2_3 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix209 = some suffix209 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix209 = some suffix211 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix211 = some suffix298 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_3 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix298 = some suffix298 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix298 = some suffix312 := by decide +kernel

private theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.l suffix313 = some suffix314 := by decide +kernel

private theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_6.r suffix314 = some suffix347 := by decide +kernel

private theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_6.r suffix348 = some suffix541 := by decide +kernel

private theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_6.r suffix542 = some suffix558 := by decide +kernel

private theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.l suffix558 = some suffix559 := by decide +kernel

private theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_6.r suffix559 = some suffix696 := by decide +kernel

private theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.l suffix696 = some suffix697 := by decide +kernel

private theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_6.r suffix697 = some suffix714 := by decide +kernel

private theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_6.r suffix715 = some suffix732 := by decide +kernel

private theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.l suffix732 = some suffix733 := by decide +kernel

private theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_6.r suffix733 = some suffix752 := by decide +kernel

private theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.l suffix752 = some suffix753 := by decide +kernel

private theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_6.r suffix753 = some suffix849 := by decide +kernel

private theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.l suffix849 = some suffix882 := by decide +kernel

private theorem ok_root_2_3_6_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l suffix883 = some suffix884 := by decide +kernel

private theorem ok_root_2_3_6_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r suffix884 = some suffix885 := by decide +kernel

private theorem ok_root_2_3_6_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l suffix885 = some suffix886 := by decide +kernel

private theorem ok_root_2_3_6_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r suffix886 = some suffix918 := by decide +kernel

private theorem ok_root_2_3_6_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l suffix918 = some suffix919 := by decide +kernel

private theorem ok_root_2_3_6_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r suffix919 = some suffix920 := by decide +kernel

private theorem ok_root_2_3_6_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l suffix920 = some suffix921 := by decide +kernel

private theorem ok_root_2_3_6_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r suffix921 = some suffix947 := by decide +kernel

private theorem ok_root_2_3_6_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l suffix947 = some suffix948 := by decide +kernel

private theorem ok_root_2_3_6_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r suffix948 = some suffix949 := by decide +kernel

private theorem ok_root_2_3_6_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l suffix949 = some suffix950 := by decide +kernel

private theorem ok_root_2_3_6_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r suffix950 = some suffix983 := by decide +kernel

private theorem ok_root_2_3_6_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_2_3_6_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r suffix984 = some suffix985 := by decide +kernel

private theorem ok_root_2_3_6_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l suffix985 = some suffix1018 := by decide +kernel

private theorem ok_root_2_3_6_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r suffix1018 = some suffix1051 := by decide +kernel

private theorem ok_root_2_3_6_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.l suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_2_3_6_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.l T5_6.r.r suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_2_3_6_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.l suffix1053 = some suffix1054 := by decide +kernel

private theorem ok_root_2_3_6_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.l.r T5_6.r.r suffix1054 = some suffix1055 := by decide +kernel

private theorem ok_root_2_3_6_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.l suffix1055 = some suffix1056 := by decide +kernel

private theorem ok_root_2_3_6_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.l T5_6.r.r suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_2_3_6_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.l suffix1057 = some suffix1058 := by decide +kernel

private theorem ok_root_2_3_6_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.l.r T5_6.r.r suffix1058 = some suffix1072 := by decide +kernel

private theorem ok_root_2_3_6_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.l suffix1072 = some suffix1104 := by decide +kernel

private theorem ok_root_2_3_6_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.l T5_6.r.r suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_2_3_6_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.l suffix1105 = some suffix1138 := by decide +kernel

private theorem ok_root_2_3_6_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.l.r T5_6.r.r suffix1138 = some suffix1170 := by decide +kernel

private theorem ok_root_2_3_6_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.l suffix1170 = some suffix1196 := by decide +kernel

private theorem ok_root_2_3_6_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.l T5_6.r.r suffix1196 = some suffix1210 := by decide +kernel

private theorem ok_root_2_3_6_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.l suffix1210 = some suffix1243 := by decide +kernel

private theorem ok_root_2_3_6_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.l.r T5_6.r.r suffix1243 = some suffix1276 := by decide +kernel

private theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.r suffix882 = some suffix1276 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.l T4_3.l T5_6.r suffix883 = some suffix1276
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix884)
            · exact ok_root_2_3_6_b17_b0
            · exact ok_root_2_3_6_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_2_3_6_b17_b2
            · exact ok_root_2_3_6_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_2_3_6_b17_b4
            · exact ok_root_2_3_6_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
            · exact ok_root_2_3_6_b17_b6
            · exact ok_root_2_3_6_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
            · exact ok_root_2_3_6_b17_b8
            · exact ok_root_2_3_6_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_3_6_b17_b10
            · exact ok_root_2_3_6_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_2_3_6_b17_b12
            · exact ok_root_2_3_6_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_2_3_6_b17_b14
            · exact ok_root_2_3_6_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_2_3_6_b17_b16
            · exact ok_root_2_3_6_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
            · exact ok_root_2_3_6_b17_b18
            · exact ok_root_2_3_6_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_2_3_6_b17_b20
            · exact ok_root_2_3_6_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_2_3_6_b17_b22
            · exact ok_root_2_3_6_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_2_3_6_b17_b24
            · exact ok_root_2_3_6_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_2_3_6_b17_b26
            · exact ok_root_2_3_6_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_2_3_6_b17_b28
            · exact ok_root_2_3_6_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1243)
            · exact ok_root_2_3_6_b17_b30
            · exact ok_root_2_3_6_b17_b31

private theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.l suffix1276 = some suffix1293 := by decide +kernel

private theorem ok_root_2_3_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l suffix1294 = some suffix1295 := by decide +kernel

private theorem ok_root_2_3_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r suffix1295 = some suffix1323 := by decide +kernel

private theorem ok_root_2_3_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l suffix1323 = some suffix1324 := by decide +kernel

private theorem ok_root_2_3_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r suffix1324 = some suffix1325 := by decide +kernel

private theorem ok_root_2_3_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l suffix1325 = some suffix1326 := by decide +kernel

private theorem ok_root_2_3_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r suffix1326 = some suffix1359 := by decide +kernel

private theorem ok_root_2_3_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_2_3_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r suffix1360 = some suffix1380 := by decide +kernel

private theorem ok_root_2_3_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l suffix1380 = some suffix1381 := by decide +kernel

private theorem ok_root_2_3_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r suffix1381 = some suffix1414 := by decide +kernel

private theorem ok_root_2_3_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l suffix1414 = some suffix1415 := by decide +kernel

private theorem ok_root_2_3_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r suffix1415 = some suffix1416 := by decide +kernel

private theorem ok_root_2_3_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l suffix1416 = some suffix1449 := by decide +kernel

private theorem ok_root_2_3_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r suffix1449 = some suffix1482 := by decide +kernel

private theorem ok_root_2_3_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l suffix1482 = some suffix1483 := by decide +kernel

private theorem ok_root_2_3_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r suffix1483 = some suffix1516 := by decide +kernel

private theorem ok_root_2_3_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.l suffix1516 = some suffix1517 := by decide +kernel

private theorem ok_root_2_3_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.l T5_6.r.r suffix1517 = some suffix1518 := by decide +kernel

private theorem ok_root_2_3_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.l suffix1518 = some suffix1519 := by decide +kernel

private theorem ok_root_2_3_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.l T4_3.r.r T5_6.r.r suffix1519 = some suffix1520 := by decide +kernel

private theorem ok_root_2_3_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.l suffix1520 = some suffix1521 := by decide +kernel

private theorem ok_root_2_3_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.l T5_6.r.r suffix1521 = some suffix1522 := by decide +kernel

private theorem ok_root_2_3_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.l suffix1522 = some suffix1523 := by decide +kernel

private theorem ok_root_2_3_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.l.r T4_3.r.r T5_6.r.r suffix1523 = some suffix1524 := by decide +kernel

private theorem ok_root_2_3_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.l suffix1524 = some suffix1550 := by decide +kernel

private theorem ok_root_2_3_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.l T5_6.r.r suffix1550 = some suffix1581 := by decide +kernel

private theorem ok_root_2_3_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.l suffix1581 = some suffix1582 := by decide +kernel

private theorem ok_root_2_3_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.l T4_3.r.r T5_6.r.r suffix1582 = some suffix1583 := by decide +kernel

private theorem ok_root_2_3_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.l suffix1583 = some suffix1616 := by decide +kernel

private theorem ok_root_2_3_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.l T5_6.r.r suffix1616 = some suffix1649 := by decide +kernel

private theorem ok_root_2_3_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.l suffix1649 = some suffix1650 := by decide +kernel

private theorem ok_root_2_3_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.l.r T4_3.r.r T5_6.r.r suffix1650 = some suffix1683 := by decide +kernel

private theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.r suffix1293 = some suffix1683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.l T4_3.r T5_6.r suffix1294 = some suffix1683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
            · exact ok_root_2_3_6_b19_b0
            · exact ok_root_2_3_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_2_3_6_b19_b2
            · exact ok_root_2_3_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
            · exact ok_root_2_3_6_b19_b4
            · exact ok_root_2_3_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_2_3_6_b19_b6
            · exact ok_root_2_3_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
            · exact ok_root_2_3_6_b19_b8
            · exact ok_root_2_3_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_2_3_6_b19_b10
            · exact ok_root_2_3_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_2_3_6_b19_b12
            · exact ok_root_2_3_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1483)
            · exact ok_root_2_3_6_b19_b14
            · exact ok_root_2_3_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
            · exact ok_root_2_3_6_b19_b16
            · exact ok_root_2_3_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
            · exact ok_root_2_3_6_b19_b18
            · exact ok_root_2_3_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_2_3_6_b19_b20
            · exact ok_root_2_3_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_2_3_6_b19_b22
            · exact ok_root_2_3_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1550)
            · exact ok_root_2_3_6_b19_b24
            · exact ok_root_2_3_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
            · exact ok_root_2_3_6_b19_b26
            · exact ok_root_2_3_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_2_3_6_b19_b28
            · exact ok_root_2_3_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1650)
            · exact ok_root_2_3_6_b19_b30
            · exact ok_root_2_3_6_b19_b31

private theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.l suffix1683 = some suffix1699 := by decide +kernel

private theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_6.r suffix1699 = some suffix1804 := by decide +kernel

private theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.l suffix1804 = some suffix1823 := by decide +kernel

private theorem ok_root_2_3_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1824 = some suffix1825 := by decide +kernel

private theorem ok_root_2_3_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1825 = some suffix1852 := by decide +kernel

private theorem ok_root_2_3_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1852 = some suffix1853 := by decide +kernel

private theorem ok_root_2_3_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1853 = some suffix1879 := by decide +kernel

private theorem ok_root_2_3_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1879 = some suffix1880 := by decide +kernel

private theorem ok_root_2_3_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1880 = some suffix1881 := by decide +kernel

private theorem ok_root_2_3_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_2_3_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1882 = some suffix1883 := by decide +kernel

private theorem ok_root_2_3_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1883 = some suffix1916 := by decide +kernel

private theorem ok_root_2_3_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1916 = some suffix1949 := by decide +kernel

private theorem ok_root_2_3_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1949 = some suffix1950 := by decide +kernel

private theorem ok_root_2_3_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1950 = some suffix1983 := by decide +kernel

private theorem ok_root_2_3_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1983 = some suffix1984 := by decide +kernel

private theorem ok_root_2_3_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1984 = some suffix2014 := by decide +kernel

private theorem ok_root_2_3_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix2014 = some suffix2015 := by decide +kernel

private theorem ok_root_2_3_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix2015 = some suffix2048 := by decide +kernel

private theorem ok_root_2_3_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix2048 = some suffix2049 := by decide +kernel

private theorem ok_root_2_3_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix2049 = some suffix2068 := by decide +kernel

private theorem ok_root_2_3_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix2068 = some suffix2069 := by decide +kernel

private theorem ok_root_2_3_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix2069 = some suffix2070 := by decide +kernel

private theorem ok_root_2_3_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix2070 = some suffix2071 := by decide +kernel

private theorem ok_root_2_3_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix2071 = some suffix2072 := by decide +kernel

private theorem ok_root_2_3_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix2072 = some suffix2073 := by decide +kernel

private theorem ok_root_2_3_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix2073 = some suffix2074 := by decide +kernel

private theorem ok_root_2_3_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix2074 = some suffix2107 := by decide +kernel

private theorem ok_root_2_3_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix2107 = some suffix2140 := by decide +kernel

private theorem ok_root_2_3_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix2140 = some suffix2141 := by decide +kernel

private theorem ok_root_2_3_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix2141 = some suffix2174 := by decide +kernel

private theorem ok_root_2_3_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix2174 = some suffix2175 := by decide +kernel

private theorem ok_root_2_3_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix2175 = some suffix2204 := by decide +kernel

private theorem ok_root_2_3_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix2204 = some suffix2205 := by decide +kernel

private theorem ok_root_2_3_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix2205 = some suffix2238 := by decide +kernel

private theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.r suffix1823 = some suffix2238 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_3.r T5_6.r suffix1824 = some suffix2238
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
            · exact ok_root_2_3_6_b23_b0
            · exact ok_root_2_3_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
            · exact ok_root_2_3_6_b23_b2
            · exact ok_root_2_3_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_2_3_6_b23_b4
            · exact ok_root_2_3_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_2_3_6_b23_b6
            · exact ok_root_2_3_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1916)
            · exact ok_root_2_3_6_b23_b8
            · exact ok_root_2_3_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_2_3_6_b23_b10
            · exact ok_root_2_3_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
            · exact ok_root_2_3_6_b23_b12
            · exact ok_root_2_3_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_2_3_6_b23_b14
            · exact ok_root_2_3_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_2_3_6_b23_b16
            · exact ok_root_2_3_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_2_3_6_b23_b18
            · exact ok_root_2_3_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2071)
            · exact ok_root_2_3_6_b23_b20
            · exact ok_root_2_3_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
            · exact ok_root_2_3_6_b23_b22
            · exact ok_root_2_3_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
            · exact ok_root_2_3_6_b23_b24
            · exact ok_root_2_3_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
            · exact ok_root_2_3_6_b23_b26
            · exact ok_root_2_3_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2175)
            · exact ok_root_2_3_6_b23_b28
            · exact ok_root_2_3_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
            · exact ok_root_2_3_6_b23_b30
            · exact ok_root_2_3_6_b23_b31

private theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_6.l suffix2238 = some suffix2431 := by decide +kernel

private theorem ok_root_2_3_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.l.l T5_6.r.l suffix2432 = some suffix2433 := by decide +kernel

private theorem ok_root_2_3_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.l.l T5_6.r.r suffix2433 = some suffix2434 := by decide +kernel

private theorem ok_root_2_3_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.l.r T5_6.r.l suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_2_3_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.l.r T5_6.r.r suffix2435 = some suffix2461 := by decide +kernel

private theorem ok_root_2_3_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.l.l T5_6.r.l suffix2461 = some suffix2462 := by decide +kernel

private theorem ok_root_2_3_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.l.l T5_6.r.r suffix2462 = some suffix2463 := by decide +kernel

private theorem ok_root_2_3_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.l.r T5_6.r.l suffix2463 = some suffix2496 := by decide +kernel

private theorem ok_root_2_3_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.l.r T5_6.r.r suffix2496 = some suffix2529 := by decide +kernel

private theorem ok_root_2_3_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.l.l T5_6.r.l suffix2529 = some suffix2530 := by decide +kernel

private theorem ok_root_2_3_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.l.l T5_6.r.r suffix2530 = some suffix2531 := by decide +kernel

private theorem ok_root_2_3_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.l.r T5_6.r.l suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_2_3_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.l.r T5_6.r.r suffix2532 = some suffix2533 := by decide +kernel

private theorem ok_root_2_3_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.l.l T5_6.r.l suffix2533 = some suffix2534 := by decide +kernel

private theorem ok_root_2_3_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.l.l T5_6.r.r suffix2534 = some suffix2535 := by decide +kernel

private theorem ok_root_2_3_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.l.r T5_6.r.l suffix2535 = some suffix2536 := by decide +kernel

private theorem ok_root_2_3_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.l.r T5_6.r.r suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_2_3_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.l.l T5_6.r.l suffix2537 = some suffix2565 := by decide +kernel

private theorem ok_root_2_3_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.l.l T5_6.r.r suffix2565 = some suffix2566 := by decide +kernel

private theorem ok_root_2_3_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.l.r T5_6.r.l suffix2566 = some suffix2599 := by decide +kernel

private theorem ok_root_2_3_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.l.r T5_6.r.r suffix2599 = some suffix2630 := by decide +kernel

private theorem ok_root_2_3_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.l.l T5_6.r.l suffix2630 = some suffix2663 := by decide +kernel

private theorem ok_root_2_3_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.l.l T5_6.r.r suffix2663 = some suffix2664 := by decide +kernel

private theorem ok_root_2_3_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.l.r T5_6.r.l suffix2664 = some suffix2697 := by decide +kernel

private theorem ok_root_2_3_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.l.r T5_6.r.r suffix2697 = some suffix2730 := by decide +kernel

private theorem ok_root_2_3_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.l.l T5_6.r.l suffix2730 = some suffix2731 := by decide +kernel

private theorem ok_root_2_3_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.l.l T5_6.r.r suffix2731 = some suffix2732 := by decide +kernel

private theorem ok_root_2_3_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.l.r T5_6.r.l suffix2732 = some suffix2733 := by decide +kernel

private theorem ok_root_2_3_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.l.r T5_6.r.r suffix2733 = some suffix2734 := by decide +kernel

private theorem ok_root_2_3_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.l.l T5_6.r.l suffix2734 = some suffix2754 := by decide +kernel

private theorem ok_root_2_3_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.l.l T5_6.r.r suffix2754 = some suffix2755 := by decide +kernel

private theorem ok_root_2_3_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.l.r T5_6.r.l suffix2755 = some suffix2788 := by decide +kernel

private theorem ok_root_2_3_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.l.r T5_6.r.r suffix2788 = some suffix2821 := by decide +kernel

private theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_6.r suffix2431 = some suffix2821 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.l T4_3.l T5_6.r suffix2432 = some suffix2821
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_2_3_6_b25_b0
            · exact ok_root_2_3_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_2_3_6_b25_b2
            · exact ok_root_2_3_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_2_3_6_b25_b4
            · exact ok_root_2_3_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_3_6_b25_b6
            · exact ok_root_2_3_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_2_3_6_b25_b8
            · exact ok_root_2_3_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_2_3_6_b25_b10
            · exact ok_root_2_3_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
            · exact ok_root_2_3_6_b25_b12
            · exact ok_root_2_3_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
            · exact ok_root_2_3_6_b25_b14
            · exact ok_root_2_3_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
            · exact ok_root_2_3_6_b25_b16
            · exact ok_root_2_3_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
            · exact ok_root_2_3_6_b25_b18
            · exact ok_root_2_3_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_2_3_6_b25_b20
            · exact ok_root_2_3_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_2_3_6_b25_b22
            · exact ok_root_2_3_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2731)
            · exact ok_root_2_3_6_b25_b24
            · exact ok_root_2_3_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2733)
            · exact ok_root_2_3_6_b25_b26
            · exact ok_root_2_3_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
            · exact ok_root_2_3_6_b25_b28
            · exact ok_root_2_3_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2788)
            · exact ok_root_2_3_6_b25_b30
            · exact ok_root_2_3_6_b25_b31

private theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_3.r T5_6.l suffix2821 = some suffix2838 := by decide +kernel

private theorem ok_root_2_3_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_2_3_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix2840 = some suffix2867 := by decide +kernel

private theorem ok_root_2_3_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix2867 = some suffix2868 := by decide +kernel

private theorem ok_root_2_3_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix2868 = some suffix2869 := by decide +kernel

private theorem ok_root_2_3_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix2869 = some suffix2902 := by decide +kernel

private theorem ok_root_2_3_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix2902 = some suffix2935 := by decide +kernel

private theorem ok_root_2_3_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix2935 = some suffix2936 := by decide +kernel

private theorem ok_root_2_3_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix2936 = some suffix2969 := by decide +kernel

private theorem ok_root_2_3_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix2969 = some suffix2970 := by decide +kernel

private theorem ok_root_2_3_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix2970 = some suffix2971 := by decide +kernel

private theorem ok_root_2_3_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix2971 = some suffix2972 := by decide +kernel

private theorem ok_root_2_3_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix2972 = some suffix2973 := by decide +kernel

private theorem ok_root_2_3_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix2973 = some suffix2974 := by decide +kernel

private theorem ok_root_2_3_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix2974 = some suffix3004 := by decide +kernel

private theorem ok_root_2_3_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix3004 = some suffix3005 := by decide +kernel

private theorem ok_root_2_3_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix3005 = some suffix3031 := by decide +kernel

private theorem ok_root_2_3_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix3031 = some suffix3058 := by decide +kernel

private theorem ok_root_2_3_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix3058 = some suffix3090 := by decide +kernel

private theorem ok_root_2_3_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix3090 = some suffix3091 := by decide +kernel

private theorem ok_root_2_3_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix3091 = some suffix3092 := by decide +kernel

private theorem ok_root_2_3_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix3092 = some suffix3125 := by decide +kernel

private theorem ok_root_2_3_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix3125 = some suffix3158 := by decide +kernel

private theorem ok_root_2_3_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix3158 = some suffix3188 := by decide +kernel

private theorem ok_root_2_3_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix3188 = some suffix3221 := by decide +kernel

private theorem ok_root_2_3_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix3221 = some suffix3222 := by decide +kernel

private theorem ok_root_2_3_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix3222 = some suffix3223 := by decide +kernel

private theorem ok_root_2_3_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix3223 = some suffix3224 := by decide +kernel

private theorem ok_root_2_3_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix3224 = some suffix3225 := by decide +kernel

private theorem ok_root_2_3_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix3225 = some suffix3258 := by decide +kernel

private theorem ok_root_2_3_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix3258 = some suffix3291 := by decide +kernel

private theorem ok_root_2_3_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix3291 = some suffix3317 := by decide +kernel

private theorem ok_root_2_3_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix3317 = some suffix3350 := by decide +kernel

private theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_3.r T5_6.r suffix2838 = some suffix3350 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.l T4_3.r T5_6.r suffix2839 = some suffix3350
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_2_3_6_b27_b0
            · exact ok_root_2_3_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
            · exact ok_root_2_3_6_b27_b2
            · exact ok_root_2_3_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_2_3_6_b27_b4
            · exact ok_root_2_3_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_2_3_6_b27_b6
            · exact ok_root_2_3_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_2_3_6_b27_b8
            · exact ok_root_2_3_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2972)
            · exact ok_root_2_3_6_b27_b10
            · exact ok_root_2_3_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
            · exact ok_root_2_3_6_b27_b12
            · exact ok_root_2_3_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3005)
            · exact ok_root_2_3_6_b27_b14
            · exact ok_root_2_3_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
            · exact ok_root_2_3_6_b27_b16
            · exact ok_root_2_3_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_2_3_6_b27_b18
            · exact ok_root_2_3_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_2_3_6_b27_b20
            · exact ok_root_2_3_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3188)
            · exact ok_root_2_3_6_b27_b22
            · exact ok_root_2_3_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
            · exact ok_root_2_3_6_b27_b24
            · exact ok_root_2_3_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_2_3_6_b27_b26
            · exact ok_root_2_3_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3258)
            · exact ok_root_2_3_6_b27_b28
            · exact ok_root_2_3_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3317)
            · exact ok_root_2_3_6_b27_b30
            · exact ok_root_2_3_6_b27_b31

private theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_3.l T5_6.l suffix3350 = some suffix3487 := by decide +kernel

private theorem ok_root_2_3_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix3488 = some suffix3489 := by decide +kernel

private theorem ok_root_2_3_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix3489 = some suffix3490 := by decide +kernel

private theorem ok_root_2_3_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix3490 = some suffix3523 := by decide +kernel

private theorem ok_root_2_3_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix3523 = some suffix3556 := by decide +kernel

private theorem ok_root_2_3_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l suffix3556 = some suffix3557 := by decide +kernel

private theorem ok_root_2_3_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_2_3_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_2_3_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_2_3_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_2_3_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r suffix3561 = some suffix3562 := by decide +kernel

private theorem ok_root_2_3_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l suffix3562 = some suffix3563 := by decide +kernel

private theorem ok_root_2_3_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r suffix3563 = some suffix3564 := by decide +kernel

private theorem ok_root_2_3_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l suffix3564 = some suffix3565 := by decide +kernel

private theorem ok_root_2_3_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r suffix3565 = some suffix3566 := by decide +kernel

private theorem ok_root_2_3_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l suffix3566 = some suffix3567 := by decide +kernel

private theorem ok_root_2_3_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r suffix3567 = some suffix3568 := by decide +kernel

private theorem ok_root_2_3_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix3568 = some suffix3595 := by decide +kernel

private theorem ok_root_2_3_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix3595 = some suffix3614 := by decide +kernel

private theorem ok_root_2_3_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix3614 = some suffix3647 := by decide +kernel

private theorem ok_root_2_3_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix3647 = some suffix3680 := by decide +kernel

private theorem ok_root_2_3_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l suffix3680 = some suffix3681 := by decide +kernel

private theorem ok_root_2_3_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r suffix3681 = some suffix3682 := by decide +kernel

private theorem ok_root_2_3_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l suffix3682 = some suffix3712 := by decide +kernel

private theorem ok_root_2_3_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r suffix3712 = some suffix3741 := by decide +kernel

private theorem ok_root_2_3_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l suffix3741 = some suffix3767 := by decide +kernel

private theorem ok_root_2_3_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r suffix3767 = some suffix3768 := by decide +kernel

private theorem ok_root_2_3_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l suffix3768 = some suffix3801 := by decide +kernel

private theorem ok_root_2_3_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r suffix3801 = some suffix3834 := by decide +kernel

private theorem ok_root_2_3_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l suffix3834 = some suffix3835 := by decide +kernel

private theorem ok_root_2_3_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r suffix3835 = some suffix3836 := by decide +kernel

private theorem ok_root_2_3_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l suffix3836 = some suffix3869 := by decide +kernel

private theorem ok_root_2_3_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r suffix3869 = some suffix3902 := by decide +kernel

private theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_3.l T5_6.r suffix3487 = some suffix3902 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_3.l T5_6.r suffix3488 = some suffix3902
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_2_3_6_b29_b0
            · exact ok_root_2_3_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_2_3_6_b29_b2
            · exact ok_root_2_3_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
            · exact ok_root_2_3_6_b29_b4
            · exact ok_root_2_3_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
            · exact ok_root_2_3_6_b29_b6
            · exact ok_root_2_3_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
            · exact ok_root_2_3_6_b29_b8
            · exact ok_root_2_3_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
            · exact ok_root_2_3_6_b29_b10
            · exact ok_root_2_3_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3565)
            · exact ok_root_2_3_6_b29_b12
            · exact ok_root_2_3_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3567)
            · exact ok_root_2_3_6_b29_b14
            · exact ok_root_2_3_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
            · exact ok_root_2_3_6_b29_b16
            · exact ok_root_2_3_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3647)
            · exact ok_root_2_3_6_b29_b18
            · exact ok_root_2_3_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
            · exact ok_root_2_3_6_b29_b20
            · exact ok_root_2_3_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3712)
            · exact ok_root_2_3_6_b29_b22
            · exact ok_root_2_3_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
            · exact ok_root_2_3_6_b29_b24
            · exact ok_root_2_3_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3801)
            · exact ok_root_2_3_6_b29_b26
            · exact ok_root_2_3_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_2_3_6_b29_b28
            · exact ok_root_2_3_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
            · exact ok_root_2_3_6_b29_b30
            · exact ok_root_2_3_6_b29_b31

private theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_3.r T5_6.l suffix3902 = some suffix3998 := by decide +kernel

private theorem ok_root_2_3_6_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.l suffix3999 = some suffix4032 := by decide +kernel

private theorem ok_root_2_3_6_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.r suffix4032 = some suffix4065 := by decide +kernel

private theorem ok_root_2_3_6_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.l suffix4065 = some suffix4066 := by decide +kernel

private theorem ok_root_2_3_6_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.r suffix4066 = some suffix4099 := by decide +kernel

private theorem ok_root_2_3_6_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.l suffix4099 = some suffix4100 := by decide +kernel

private theorem ok_root_2_3_6_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.r suffix4100 = some suffix4133 := by decide +kernel

private theorem ok_root_2_3_6_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.l suffix4133 = some suffix4134 := by decide +kernel

private theorem ok_root_2_3_6_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.r suffix4134 = some suffix4167 := by decide +kernel

private theorem ok_root_2_3_6_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.l suffix4167 = some suffix4168 := by decide +kernel

private theorem ok_root_2_3_6_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.r suffix4168 = some suffix4201 := by decide +kernel

private theorem ok_root_2_3_6_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.l suffix4201 = some suffix4202 := by decide +kernel

private theorem ok_root_2_3_6_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.r suffix4202 = some suffix4235 := by decide +kernel

private theorem ok_root_2_3_6_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.l suffix4235 = some suffix4236 := by decide +kernel

private theorem ok_root_2_3_6_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.r suffix4236 = some suffix4269 := by decide +kernel

private theorem ok_root_2_3_6_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.l suffix4269 = some suffix4270 := by decide +kernel

private theorem ok_root_2_3_6_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.r suffix4270 = some suffix4303 := by decide +kernel

private theorem ok_root_2_3_6_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.l suffix4303 = some suffix4336 := by decide +kernel

private theorem ok_root_2_3_6_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.l T5_6.r.r suffix4336 = some suffix4369 := by decide +kernel

private theorem ok_root_2_3_6_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.l suffix4369 = some suffix4402 := by decide +kernel

private theorem ok_root_2_3_6_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.r T5_6.r.r suffix4402 = some suffix4435 := by decide +kernel

private theorem ok_root_2_3_6_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.l suffix4435 = some suffix4468 := by decide +kernel

private theorem ok_root_2_3_6_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.l T5_6.r.r suffix4468 = some suffix4501 := by decide +kernel

private theorem ok_root_2_3_6_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.l suffix4501 = some suffix4534 := by decide +kernel

private theorem ok_root_2_3_6_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.r T5_6.r.r suffix4534 = some suffix4567 := by decide +kernel

private theorem ok_root_2_3_6_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.l suffix4567 = some suffix4600 := by decide +kernel

private theorem ok_root_2_3_6_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.l T5_6.r.r suffix4600 = some suffix4633 := by decide +kernel

private theorem ok_root_2_3_6_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.l suffix4633 = some suffix4666 := by decide +kernel

private theorem ok_root_2_3_6_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.r T5_6.r.r suffix4666 = some suffix4699 := by decide +kernel

private theorem ok_root_2_3_6_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.l suffix4699 = some suffix4732 := by decide +kernel

private theorem ok_root_2_3_6_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.l T5_6.r.r suffix4732 = some suffix4765 := by decide +kernel

private theorem ok_root_2_3_6_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.l suffix4765 = some suffix4798 := by decide +kernel

private theorem ok_root_2_3_6_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.r T5_6.r.r suffix4798 = some suffix4831 := by decide +kernel

private theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_3.r T5_6.r suffix3998 = some suffix4831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_3.r T5_6.r suffix3999 = some suffix4831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4167)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4032)
            · exact ok_root_2_3_6_b31_b0
            · exact ok_root_2_3_6_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4066)
            · exact ok_root_2_3_6_b31_b2
            · exact ok_root_2_3_6_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4100)
            · exact ok_root_2_3_6_b31_b4
            · exact ok_root_2_3_6_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
            · exact ok_root_2_3_6_b31_b6
            · exact ok_root_2_3_6_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4168)
            · exact ok_root_2_3_6_b31_b8
            · exact ok_root_2_3_6_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
            · exact ok_root_2_3_6_b31_b10
            · exact ok_root_2_3_6_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4236)
            · exact ok_root_2_3_6_b31_b12
            · exact ok_root_2_3_6_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
            · exact ok_root_2_3_6_b31_b14
            · exact ok_root_2_3_6_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
            · exact ok_root_2_3_6_b31_b16
            · exact ok_root_2_3_6_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
            · exact ok_root_2_3_6_b31_b18
            · exact ok_root_2_3_6_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4468)
            · exact ok_root_2_3_6_b31_b20
            · exact ok_root_2_3_6_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4534)
            · exact ok_root_2_3_6_b31_b22
            · exact ok_root_2_3_6_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4600)
            · exact ok_root_2_3_6_b31_b24
            · exact ok_root_2_3_6_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4666)
            · exact ok_root_2_3_6_b31_b26
            · exact ok_root_2_3_6_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
            · exact ok_root_2_3_6_b31_b28
            · exact ok_root_2_3_6_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4798)
            · exact ok_root_2_3_6_b31_b30
            · exact ok_root_2_3_6_b31_b31

private theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_6 T2_3 T3_2 T4_3 T5_6 suffix312 = some suffix4831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_3 T5_6 suffix313 = some suffix4831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

private theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.l suffix4832 = some suffix4845 := by decide +kernel

private theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.r suffix4845 = some suffix4846 := by decide +kernel

private theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.l suffix4846 = some suffix4941 := by decide +kernel

private theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.r suffix4941 = some suffix4942 := by decide +kernel

private theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.l suffix4942 = some suffix4943 := by decide +kernel

private theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.r suffix4943 = some suffix4943 := by decide +kernel

private theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.l suffix4943 = some suffix5061 := by decide +kernel

private theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.r suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.l suffix5062 = some suffix5066 := by decide +kernel

private theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.r suffix5066 = some suffix5066 := by decide +kernel

private theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.l suffix5066 = some suffix5088 := by decide +kernel

private theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.r suffix5088 = some suffix5089 := by decide +kernel

private theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.l suffix5089 = some suffix5090 := by decide +kernel

private theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.r suffix5090 = some suffix5090 := by decide +kernel

private theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.l suffix5090 = some suffix5178 := by decide +kernel

private theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.r suffix5178 = some suffix5179 := by decide +kernel

private theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.l suffix5179 = some suffix5198 := by decide +kernel

private theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.r suffix5198 = some suffix5199 := by decide +kernel

private theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.l suffix5199 = some suffix5421 := by decide +kernel

private theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.r suffix5421 = some suffix5422 := by decide +kernel

private theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.l suffix5422 = some suffix5433 := by decide +kernel

private theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.r suffix5433 = some suffix5433 := by decide +kernel

private theorem ok_root_2_3_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix5434 = some suffix5451 := by decide +kernel

private theorem ok_root_2_3_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix5451 = some suffix5452 := by decide +kernel

private theorem ok_root_2_3_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix5452 = some suffix5472 := by decide +kernel

private theorem ok_root_2_3_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix5472 = some suffix5473 := by decide +kernel

private theorem ok_root_2_3_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix5473 = some suffix5474 := by decide +kernel

private theorem ok_root_2_3_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix5474 = some suffix5474 := by decide +kernel

private theorem ok_root_2_3_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix5474 = some suffix5481 := by decide +kernel

private theorem ok_root_2_3_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix5481 = some suffix5482 := by decide +kernel

private theorem ok_root_2_3_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix5482 = some suffix5515 := by decide +kernel

private theorem ok_root_2_3_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix5515 = some suffix5516 := by decide +kernel

private theorem ok_root_2_3_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix5516 = some suffix5549 := by decide +kernel

private theorem ok_root_2_3_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix5549 = some suffix5577 := by decide +kernel

private theorem ok_root_2_3_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix5577 = some suffix5578 := by decide +kernel

private theorem ok_root_2_3_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix5578 = some suffix5579 := by decide +kernel

private theorem ok_root_2_3_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix5579 = some suffix5612 := by decide +kernel

private theorem ok_root_2_3_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix5612 = some suffix5631 := by decide +kernel

private theorem ok_root_2_3_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix5631 = some suffix5632 := by decide +kernel

private theorem ok_root_2_3_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix5632 = some suffix5633 := by decide +kernel

private theorem ok_root_2_3_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix5633 = some suffix5646 := by decide +kernel

private theorem ok_root_2_3_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix5646 = some suffix5647 := by decide +kernel

private theorem ok_root_2_3_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix5647 = some suffix5648 := by decide +kernel

private theorem ok_root_2_3_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix5648 = some suffix5648 := by decide +kernel

private theorem ok_root_2_3_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix5648 = some suffix5649 := by decide +kernel

private theorem ok_root_2_3_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix5649 = some suffix5650 := by decide +kernel

private theorem ok_root_2_3_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix5650 = some suffix5682 := by decide +kernel

private theorem ok_root_2_3_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix5682 = some suffix5683 := by decide +kernel

private theorem ok_root_2_3_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix5683 = some suffix5716 := by decide +kernel

private theorem ok_root_2_3_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix5716 = some suffix5739 := by decide +kernel

private theorem ok_root_2_3_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix5739 = some suffix5759 := by decide +kernel

private theorem ok_root_2_3_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix5759 = some suffix5760 := by decide +kernel

private theorem ok_root_2_3_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix5760 = some suffix5792 := by decide +kernel

private theorem ok_root_2_3_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix5792 = some suffix5809 := by decide +kernel

private theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.l suffix5433 = some suffix5809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.l suffix5434 = some suffix5809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
            · exact ok_root_2_3_7_b22_b0
            · exact ok_root_2_3_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_2_3_7_b22_b2
            · exact ok_root_2_3_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
            · exact ok_root_2_3_7_b22_b4
            · exact ok_root_2_3_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
            · exact ok_root_2_3_7_b22_b6
            · exact ok_root_2_3_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
            · exact ok_root_2_3_7_b22_b8
            · exact ok_root_2_3_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5549)
            · exact ok_root_2_3_7_b22_b10
            · exact ok_root_2_3_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_2_3_7_b22_b12
            · exact ok_root_2_3_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
            · exact ok_root_2_3_7_b22_b14
            · exact ok_root_2_3_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5632)
            · exact ok_root_2_3_7_b22_b16
            · exact ok_root_2_3_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_2_3_7_b22_b18
            · exact ok_root_2_3_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
            · exact ok_root_2_3_7_b22_b20
            · exact ok_root_2_3_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
            · exact ok_root_2_3_7_b22_b22
            · exact ok_root_2_3_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
            · exact ok_root_2_3_7_b22_b24
            · exact ok_root_2_3_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_2_3_7_b22_b26
            · exact ok_root_2_3_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
            · exact ok_root_2_3_7_b22_b28
            · exact ok_root_2_3_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5792)
            · exact ok_root_2_3_7_b22_b30
            · exact ok_root_2_3_7_b22_b31

private theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.r suffix5809 = some suffix5810 := by decide +kernel

private theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.l suffix5810 = some suffix5827 := by decide +kernel

private theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.r suffix5827 = some suffix5827 := by decide +kernel

private theorem ok_root_2_3_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.l suffix5828 = some suffix5829 := by decide +kernel

private theorem ok_root_2_3_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.r suffix5829 = some suffix5830 := by decide +kernel

private theorem ok_root_2_3_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.l suffix5830 = some suffix5831 := by decide +kernel

private theorem ok_root_2_3_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.r suffix5831 = some suffix5832 := by decide +kernel

private theorem ok_root_2_3_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.l suffix5832 = some suffix5865 := by decide +kernel

private theorem ok_root_2_3_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.r suffix5865 = some suffix5866 := by decide +kernel

private theorem ok_root_2_3_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.l suffix5866 = some suffix5898 := by decide +kernel

private theorem ok_root_2_3_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.r suffix5898 = some suffix5899 := by decide +kernel

private theorem ok_root_2_3_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.l T5_7.l.l suffix5899 = some suffix5900 := by decide +kernel

private theorem ok_root_2_3_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.l T5_7.l.r suffix5900 = some suffix5900 := by decide +kernel

private theorem ok_root_2_3_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.r T5_7.l.l suffix5900 = some suffix5901 := by decide +kernel

private theorem ok_root_2_3_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.l.l T4_3.r.r T5_7.l.r suffix5901 = some suffix5901 := by decide +kernel

private theorem ok_root_2_3_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.l T5_7.l.l suffix5901 = some suffix5924 := by decide +kernel

private theorem ok_root_2_3_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.l T5_7.l.r suffix5924 = some suffix5925 := by decide +kernel

private theorem ok_root_2_3_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.r T5_7.l.l suffix5925 = some suffix5943 := by decide +kernel

private theorem ok_root_2_3_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.l.r T4_3.r.r T5_7.l.r suffix5943 = some suffix5944 := by decide +kernel

private theorem ok_root_2_3_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.l suffix5944 = some suffix5945 := by decide +kernel

private theorem ok_root_2_3_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.r suffix5945 = some suffix5946 := by decide +kernel

private theorem ok_root_2_3_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.l suffix5946 = some suffix5947 := by decide +kernel

private theorem ok_root_2_3_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.r suffix5947 = some suffix5948 := by decide +kernel

private theorem ok_root_2_3_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.l suffix5948 = some suffix5981 := by decide +kernel

private theorem ok_root_2_3_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.r suffix5981 = some suffix5982 := by decide +kernel

private theorem ok_root_2_3_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.l suffix5982 = some suffix6015 := by decide +kernel

private theorem ok_root_2_3_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.r suffix6015 = some suffix6016 := by decide +kernel

private theorem ok_root_2_3_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.l T5_7.l.l suffix6016 = some suffix6017 := by decide +kernel

private theorem ok_root_2_3_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.l T5_7.l.r suffix6017 = some suffix6017 := by decide +kernel

private theorem ok_root_2_3_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.r T5_7.l.l suffix6017 = some suffix6018 := by decide +kernel

private theorem ok_root_2_3_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.l.l T4_3.r.r T5_7.l.r suffix6018 = some suffix6019 := by decide +kernel

private theorem ok_root_2_3_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.l T5_7.l.l suffix6019 = some suffix6050 := by decide +kernel

private theorem ok_root_2_3_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.l T5_7.l.r suffix6050 = some suffix6051 := by decide +kernel

private theorem ok_root_2_3_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.r T5_7.l.l suffix6051 = some suffix6084 := by decide +kernel

private theorem ok_root_2_3_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.l.r T4_3.r.r T5_7.l.r suffix6084 = some suffix6085 := by decide +kernel

private theorem ok_root_2_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_3.r T5_7.l suffix5827 = some suffix6085 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.l T4_3.r T5_7.l suffix5828 = some suffix6085
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
            · exact ok_root_2_3_7_b26_b0
            · exact ok_root_2_3_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
            · exact ok_root_2_3_7_b26_b2
            · exact ok_root_2_3_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5865)
            · exact ok_root_2_3_7_b26_b4
            · exact ok_root_2_3_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
            · exact ok_root_2_3_7_b26_b6
            · exact ok_root_2_3_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
            · exact ok_root_2_3_7_b26_b8
            · exact ok_root_2_3_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
            · exact ok_root_2_3_7_b26_b10
            · exact ok_root_2_3_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
            · exact ok_root_2_3_7_b26_b12
            · exact ok_root_2_3_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
            · exact ok_root_2_3_7_b26_b14
            · exact ok_root_2_3_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5945)
            · exact ok_root_2_3_7_b26_b16
            · exact ok_root_2_3_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
            · exact ok_root_2_3_7_b26_b18
            · exact ok_root_2_3_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
            · exact ok_root_2_3_7_b26_b20
            · exact ok_root_2_3_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
            · exact ok_root_2_3_7_b26_b22
            · exact ok_root_2_3_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6017)
            · exact ok_root_2_3_7_b26_b24
            · exact ok_root_2_3_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6018)
            · exact ok_root_2_3_7_b26_b26
            · exact ok_root_2_3_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6050)
            · exact ok_root_2_3_7_b26_b28
            · exact ok_root_2_3_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6084)
            · exact ok_root_2_3_7_b26_b30
            · exact ok_root_2_3_7_b26_b31

private theorem ok_root_2_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_3.r T5_7.r suffix6085 = some suffix6086 := by decide +kernel

private theorem ok_root_2_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.r T4_3.l T5_7.l suffix6086 = some suffix6130 := by decide +kernel

private theorem ok_root_2_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.r T4_3.l T5_7.r suffix6130 = some suffix6131 := by decide +kernel

private theorem ok_root_2_3_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix6132 = some suffix6165 := by decide +kernel

private theorem ok_root_2_3_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix6165 = some suffix6166 := by decide +kernel

private theorem ok_root_2_3_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix6166 = some suffix6199 := by decide +kernel

private theorem ok_root_2_3_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix6199 = some suffix6232 := by decide +kernel

private theorem ok_root_2_3_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix6232 = some suffix6265 := by decide +kernel

private theorem ok_root_2_3_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix6265 = some suffix6266 := by decide +kernel

private theorem ok_root_2_3_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix6266 = some suffix6299 := by decide +kernel

private theorem ok_root_2_3_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix6299 = some suffix6330 := by decide +kernel

private theorem ok_root_2_3_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix6330 = some suffix6362 := by decide +kernel

private theorem ok_root_2_3_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix6362 = some suffix6363 := by decide +kernel

private theorem ok_root_2_3_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix6363 = some suffix6396 := by decide +kernel

private theorem ok_root_2_3_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix6396 = some suffix6397 := by decide +kernel

private theorem ok_root_2_3_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix6397 = some suffix6398 := by decide +kernel

private theorem ok_root_2_3_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix6398 = some suffix6399 := by decide +kernel

private theorem ok_root_2_3_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix6399 = some suffix6432 := by decide +kernel

private theorem ok_root_2_3_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix6432 = some suffix6463 := by decide +kernel

private theorem ok_root_2_3_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix6463 = some suffix6496 := by decide +kernel

private theorem ok_root_2_3_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix6496 = some suffix6497 := by decide +kernel

private theorem ok_root_2_3_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix6497 = some suffix6530 := by decide +kernel

private theorem ok_root_2_3_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix6530 = some suffix6563 := by decide +kernel

private theorem ok_root_2_3_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix6563 = some suffix6596 := by decide +kernel

private theorem ok_root_2_3_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix6596 = some suffix6597 := by decide +kernel

private theorem ok_root_2_3_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix6597 = some suffix6630 := by decide +kernel

private theorem ok_root_2_3_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix6630 = some suffix6663 := by decide +kernel

private theorem ok_root_2_3_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix6663 = some suffix6696 := by decide +kernel

private theorem ok_root_2_3_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix6696 = some suffix6697 := by decide +kernel

private theorem ok_root_2_3_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix6697 = some suffix6730 := by decide +kernel

private theorem ok_root_2_3_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix6730 = some suffix6763 := by decide +kernel

private theorem ok_root_2_3_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix6763 = some suffix6796 := by decide +kernel

private theorem ok_root_2_3_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix6796 = some suffix6797 := by decide +kernel

private theorem ok_root_2_3_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix6797 = some suffix6830 := by decide +kernel

private theorem ok_root_2_3_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix6830 = some suffix6863 := by decide +kernel

private theorem ok_root_2_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.r T4_3.r T5_7.l suffix6131 = some suffix6863 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_3.r T5_7.l suffix6132 = some suffix6863
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6463)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6165)
            · exact ok_root_2_3_7_b30_b0
            · exact ok_root_2_3_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
            · exact ok_root_2_3_7_b30_b2
            · exact ok_root_2_3_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
            · exact ok_root_2_3_7_b30_b4
            · exact ok_root_2_3_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
            · exact ok_root_2_3_7_b30_b6
            · exact ok_root_2_3_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6362)
            · exact ok_root_2_3_7_b30_b8
            · exact ok_root_2_3_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6396)
            · exact ok_root_2_3_7_b30_b10
            · exact ok_root_2_3_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6398)
            · exact ok_root_2_3_7_b30_b12
            · exact ok_root_2_3_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_2_3_7_b30_b14
            · exact ok_root_2_3_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6496)
            · exact ok_root_2_3_7_b30_b16
            · exact ok_root_2_3_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6530)
            · exact ok_root_2_3_7_b30_b18
            · exact ok_root_2_3_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6596)
            · exact ok_root_2_3_7_b30_b20
            · exact ok_root_2_3_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
            · exact ok_root_2_3_7_b30_b22
            · exact ok_root_2_3_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6696)
            · exact ok_root_2_3_7_b30_b24
            · exact ok_root_2_3_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6730)
            · exact ok_root_2_3_7_b30_b26
            · exact ok_root_2_3_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6796)
            · exact ok_root_2_3_7_b30_b28
            · exact ok_root_2_3_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
            · exact ok_root_2_3_7_b30_b30
            · exact ok_root_2_3_7_b30_b31

private theorem ok_root_2_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.r T4_3.r T5_7.r suffix6863 = some suffix6864 := by decide +kernel

private theorem ok_root_2_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_7.v) T1_6 T2_3 T3_2 T4_3 T5_7 suffix4831 = some suffix6864 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_3 T5_7 suffix4832 = some suffix6864
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4845)
            · exact ok_root_2_3_7_b0
            · exact ok_root_2_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4941)
            · exact ok_root_2_3_7_b2
            · exact ok_root_2_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4943)
            · exact ok_root_2_3_7_b4
            · exact ok_root_2_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
            · exact ok_root_2_3_7_b6
            · exact ok_root_2_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
            · exact ok_root_2_3_7_b8
            · exact ok_root_2_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
            · exact ok_root_2_3_7_b10
            · exact ok_root_2_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5090)
            · exact ok_root_2_3_7_b12
            · exact ok_root_2_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
            · exact ok_root_2_3_7_b14
            · exact ok_root_2_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5422)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
            · exact ok_root_2_3_7_b16
            · exact ok_root_2_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5421)
            · exact ok_root_2_3_7_b18
            · exact ok_root_2_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5433)
            · exact ok_root_2_3_7_b20
            · exact ok_root_2_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
            · exact ok_root_2_3_7_b22
            · exact ok_root_2_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5827)
            · exact ok_root_2_3_7_b24
            · exact ok_root_2_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6085)
            · exact ok_root_2_3_7_b26
            · exact ok_root_2_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
            · exact ok_root_2_3_7_b28
            · exact ok_root_2_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
            · exact ok_root_2_3_7_b30
            · exact ok_root_2_3_7_b31

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix6864 = some suffix6865 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix298 = some suffix6865 := by
  have h12 : allH [] run_root_2_3 suffix6865 = some suffix6865 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

private noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_3 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix6865 = some suffix6865 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix6865 = some suffix6866 := by decide +kernel

private theorem ok_root_2_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.l suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_2_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_6.r suffix6868 = some suffix6875 := by decide +kernel

private theorem ok_root_2_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.l suffix6875 = some suffix6875 := by decide +kernel

private theorem ok_root_2_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_6.r suffix6875 = some suffix6875 := by decide +kernel

private theorem ok_root_2_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.l suffix6875 = some suffix6876 := by decide +kernel

private theorem ok_root_2_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_6.r suffix6876 = some suffix6919 := by decide +kernel

private theorem ok_root_2_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.l suffix6919 = some suffix6919 := by decide +kernel

private theorem ok_root_2_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_6.r suffix6919 = some suffix6920 := by decide +kernel

private theorem ok_root_2_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.l suffix6920 = some suffix6920 := by decide +kernel

private theorem ok_root_2_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_6.r suffix6920 = some suffix6924 := by decide +kernel

private theorem ok_root_2_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.l suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_2_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_6.r suffix6924 = some suffix6924 := by decide +kernel

private theorem ok_root_2_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.l suffix6924 = some suffix6925 := by decide +kernel

private theorem ok_root_2_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_6.r suffix6925 = some suffix6969 := by decide +kernel

private theorem ok_root_2_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.l suffix6969 = some suffix6969 := by decide +kernel

private theorem ok_root_2_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_6.r suffix6969 = some suffix6970 := by decide +kernel

private theorem ok_root_2_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.l suffix6970 = some suffix6971 := by decide +kernel

private theorem ok_root_2_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_6.r suffix6971 = some suffix6994 := by decide +kernel

private theorem ok_root_2_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.l suffix6994 = some suffix6994 := by decide +kernel

private theorem ok_root_2_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_6.r suffix6994 = some suffix6994 := by decide +kernel

private theorem ok_root_2_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.l suffix6994 = some suffix6995 := by decide +kernel

private theorem ok_root_2_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_6.r suffix6995 = some suffix7118 := by decide +kernel

private theorem ok_root_2_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.l suffix7118 = some suffix7118 := by decide +kernel

private theorem ok_root_2_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_6.r suffix7118 = some suffix7119 := by decide +kernel

private theorem ok_root_2_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.l suffix7119 = some suffix7120 := by decide +kernel

private theorem ok_root_2_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_6.r suffix7120 = some suffix7133 := by decide +kernel

private theorem ok_root_2_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.l suffix7133 = some suffix7133 := by decide +kernel

private theorem ok_root_2_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_6.r suffix7133 = some suffix7133 := by decide +kernel

private theorem ok_root_2_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.l suffix7133 = some suffix7142 := by decide +kernel

private theorem ok_root_2_4_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l suffix7143 = some suffix7144 := by decide +kernel

private theorem ok_root_2_4_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r suffix7144 = some suffix7177 := by decide +kernel

private theorem ok_root_2_4_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l suffix7177 = some suffix7178 := by decide +kernel

private theorem ok_root_2_4_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r suffix7178 = some suffix7179 := by decide +kernel

private theorem ok_root_2_4_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l suffix7179 = some suffix7180 := by decide +kernel

private theorem ok_root_2_4_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r suffix7180 = some suffix7213 := by decide +kernel

private theorem ok_root_2_4_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l suffix7213 = some suffix7214 := by decide +kernel

private theorem ok_root_2_4_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r suffix7214 = some suffix7215 := by decide +kernel

private theorem ok_root_2_4_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l suffix7215 = some suffix7216 := by decide +kernel

private theorem ok_root_2_4_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r suffix7216 = some suffix7247 := by decide +kernel

private theorem ok_root_2_4_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l suffix7247 = some suffix7247 := by decide +kernel

private theorem ok_root_2_4_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r suffix7247 = some suffix7248 := by decide +kernel

private theorem ok_root_2_4_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l suffix7248 = some suffix7249 := by decide +kernel

private theorem ok_root_2_4_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r suffix7249 = some suffix7282 := by decide +kernel

private theorem ok_root_2_4_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l suffix7282 = some suffix7283 := by decide +kernel

private theorem ok_root_2_4_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r suffix7283 = some suffix7284 := by decide +kernel

private theorem ok_root_2_4_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.l suffix7284 = some suffix7285 := by decide +kernel

private theorem ok_root_2_4_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_6.r.r suffix7285 = some suffix7318 := by decide +kernel

private theorem ok_root_2_4_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.l suffix7318 = some suffix7319 := by decide +kernel

private theorem ok_root_2_4_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_6.r.r suffix7319 = some suffix7320 := by decide +kernel

private theorem ok_root_2_4_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.l suffix7320 = some suffix7321 := by decide +kernel

private theorem ok_root_2_4_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_6.r.r suffix7321 = some suffix7354 := by decide +kernel

private theorem ok_root_2_4_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.l suffix7354 = some suffix7355 := by decide +kernel

private theorem ok_root_2_4_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_6.r.r suffix7355 = some suffix7356 := by decide +kernel

private theorem ok_root_2_4_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.l suffix7356 = some suffix7357 := by decide +kernel

private theorem ok_root_2_4_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_6.r.r suffix7357 = some suffix7390 := by decide +kernel

private theorem ok_root_2_4_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.l suffix7390 = some suffix7391 := by decide +kernel

private theorem ok_root_2_4_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_6.r.r suffix7391 = some suffix7392 := by decide +kernel

private theorem ok_root_2_4_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.l suffix7392 = some suffix7425 := by decide +kernel

private theorem ok_root_2_4_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_6.r.r suffix7425 = some suffix7458 := by decide +kernel

private theorem ok_root_2_4_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.l suffix7458 = some suffix7459 := by decide +kernel

private theorem ok_root_2_4_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_6.r.r suffix7459 = some suffix7460 := by decide +kernel

private theorem ok_root_2_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.r suffix7142 = some suffix7460 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_4.l T5_6.r suffix7143 = some suffix7460
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7215)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7144)
            · exact ok_root_2_4_6_b29_b0
            · exact ok_root_2_4_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7178)
            · exact ok_root_2_4_6_b29_b2
            · exact ok_root_2_4_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
            · exact ok_root_2_4_6_b29_b4
            · exact ok_root_2_4_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7214)
            · exact ok_root_2_4_6_b29_b6
            · exact ok_root_2_4_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7216)
            · exact ok_root_2_4_6_b29_b8
            · exact ok_root_2_4_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
            · exact ok_root_2_4_6_b29_b10
            · exact ok_root_2_4_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
            · exact ok_root_2_4_6_b29_b12
            · exact ok_root_2_4_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7283)
            · exact ok_root_2_4_6_b29_b14
            · exact ok_root_2_4_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
            · exact ok_root_2_4_6_b29_b16
            · exact ok_root_2_4_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7319)
            · exact ok_root_2_4_6_b29_b18
            · exact ok_root_2_4_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_2_4_6_b29_b20
            · exact ok_root_2_4_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
            · exact ok_root_2_4_6_b29_b22
            · exact ok_root_2_4_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_2_4_6_b29_b24
            · exact ok_root_2_4_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7391)
            · exact ok_root_2_4_6_b29_b26
            · exact ok_root_2_4_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_2_4_6_b29_b28
            · exact ok_root_2_4_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
            · exact ok_root_2_4_6_b29_b30
            · exact ok_root_2_4_6_b29_b31

private theorem ok_root_2_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.l suffix7460 = some suffix7460 := by decide +kernel

private theorem ok_root_2_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_6.r suffix7460 = some suffix7461 := by decide +kernel

private theorem ok_root_2_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_4.v).add T5_6.v) T1_6 T2_3 T3_2 T4_4 T5_6 suffix6866 = some suffix7461 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_4 T5_6 suffix6867 = some suffix7461
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_2_4_6_b0
            · exact ok_root_2_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_2_4_6_b2
            · exact ok_root_2_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6876)
            · exact ok_root_2_4_6_b4
            · exact ok_root_2_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_2_4_6_b6
            · exact ok_root_2_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6920)
            · exact ok_root_2_4_6_b8
            · exact ok_root_2_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_2_4_6_b10
            · exact ok_root_2_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_2_4_6_b12
            · exact ok_root_2_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
            · exact ok_root_2_4_6_b14
            · exact ok_root_2_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
            · exact ok_root_2_4_6_b16
            · exact ok_root_2_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
            · exact ok_root_2_4_6_b18
            · exact ok_root_2_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_2_4_6_b20
            · exact ok_root_2_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7118)
            · exact ok_root_2_4_6_b22
            · exact ok_root_2_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7120)
            · exact ok_root_2_4_6_b24
            · exact ok_root_2_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7133)
            · exact ok_root_2_4_6_b26
            · exact ok_root_2_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7142)
            · exact ok_root_2_4_6_b28
            · exact ok_root_2_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
            · exact ok_root_2_4_6_b30
            · exact ok_root_2_4_6_b31

private theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.l suffix7462 = some suffix7483 := by decide +kernel

private theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.l T5_7.r suffix7483 = some suffix7484 := by decide +kernel

private theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.l suffix7484 = some suffix7485 := by decide +kernel

private theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_4.r T5_7.r suffix7485 = some suffix7486 := by decide +kernel

private theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.l suffix7486 = some suffix7604 := by decide +kernel

private theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.l T5_7.r suffix7604 = some suffix7609 := by decide +kernel

private theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.l suffix7609 = some suffix7612 := by decide +kernel

private theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_4.r T5_7.r suffix7612 = some suffix7613 := by decide +kernel

private theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.l suffix7613 = some suffix7618 := by decide +kernel

private theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.l T5_7.r suffix7618 = some suffix7619 := by decide +kernel

private theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.l suffix7619 = some suffix7619 := by decide +kernel

private theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_4.r T5_7.r suffix7619 = some suffix7619 := by decide +kernel

private theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.l suffix7619 = some suffix7828 := by decide +kernel

private theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.l T5_7.r suffix7828 = some suffix7835 := by decide +kernel

private theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.l suffix7835 = some suffix7840 := by decide +kernel

private theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_4.r T5_7.r suffix7840 = some suffix7842 := by decide +kernel

private theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.l suffix7842 = some suffix7907 := by decide +kernel

private theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.l T5_7.r suffix7907 = some suffix7910 := by decide +kernel

private theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.l suffix7910 = some suffix7911 := by decide +kernel

private theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_4.r T5_7.r suffix7911 = some suffix7912 := by decide +kernel

private theorem ok_root_2_4_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix7913 = some suffix7924 := by decide +kernel

private theorem ok_root_2_4_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix7924 = some suffix7925 := by decide +kernel

private theorem ok_root_2_4_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix7925 = some suffix7926 := by decide +kernel

private theorem ok_root_2_4_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix7926 = some suffix7927 := by decide +kernel

private theorem ok_root_2_4_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix7927 = some suffix7934 := by decide +kernel

private theorem ok_root_2_4_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix7934 = some suffix7935 := by decide +kernel

private theorem ok_root_2_4_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix7935 = some suffix7936 := by decide +kernel

private theorem ok_root_2_4_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix7936 = some suffix7937 := by decide +kernel

private theorem ok_root_2_4_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix7937 = some suffix7970 := by decide +kernel

private theorem ok_root_2_4_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix7970 = some suffix8000 := by decide +kernel

private theorem ok_root_2_4_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8000 = some suffix8012 := by decide +kernel

private theorem ok_root_2_4_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8012 = some suffix8021 := by decide +kernel

private theorem ok_root_2_4_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8021 = some suffix8054 := by decide +kernel

private theorem ok_root_2_4_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8054 = some suffix8081 := by decide +kernel

private theorem ok_root_2_4_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8081 = some suffix8101 := by decide +kernel

private theorem ok_root_2_4_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix8101 = some suffix8120 := by decide +kernel

private theorem ok_root_2_4_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix8120 = some suffix8121 := by decide +kernel

private theorem ok_root_2_4_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix8121 = some suffix8122 := by decide +kernel

private theorem ok_root_2_4_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix8122 = some suffix8122 := by decide +kernel

private theorem ok_root_2_4_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix8122 = some suffix8122 := by decide +kernel

private theorem ok_root_2_4_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix8122 = some suffix8123 := by decide +kernel

private theorem ok_root_2_4_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix8123 = some suffix8124 := by decide +kernel

private theorem ok_root_2_4_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix8124 = some suffix8125 := by decide +kernel

private theorem ok_root_2_4_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix8125 = some suffix8125 := by decide +kernel

private theorem ok_root_2_4_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix8125 = some suffix8156 := by decide +kernel

private theorem ok_root_2_4_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix8156 = some suffix8178 := by decide +kernel

private theorem ok_root_2_4_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8178 = some suffix8179 := by decide +kernel

private theorem ok_root_2_4_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8179 = some suffix8184 := by decide +kernel

private theorem ok_root_2_4_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8184 = some suffix8217 := by decide +kernel

private theorem ok_root_2_4_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8217 = some suffix8240 := by decide +kernel

private theorem ok_root_2_4_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8240 = some suffix8259 := by decide +kernel

private theorem ok_root_2_4_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix8259 = some suffix8273 := by decide +kernel

private theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.l suffix7912 = some suffix8273 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.l suffix7913 = some suffix8273
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7937)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7924)
            · exact ok_root_2_4_7_b20_b0
            · exact ok_root_2_4_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_2_4_7_b20_b2
            · exact ok_root_2_4_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_2_4_7_b20_b4
            · exact ok_root_2_4_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7936)
            · exact ok_root_2_4_7_b20_b6
            · exact ok_root_2_4_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_4_7_b20_b8
            · exact ok_root_2_4_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8012)
            · exact ok_root_2_4_7_b20_b10
            · exact ok_root_2_4_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8054)
            · exact ok_root_2_4_7_b20_b12
            · exact ok_root_2_4_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
            · exact ok_root_2_4_7_b20_b14
            · exact ok_root_2_4_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
            · exact ok_root_2_4_7_b20_b16
            · exact ok_root_2_4_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
            · exact ok_root_2_4_7_b20_b18
            · exact ok_root_2_4_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_2_4_7_b20_b20
            · exact ok_root_2_4_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
            · exact ok_root_2_4_7_b20_b22
            · exact ok_root_2_4_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
            · exact ok_root_2_4_7_b20_b24
            · exact ok_root_2_4_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_2_4_7_b20_b26
            · exact ok_root_2_4_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8217)
            · exact ok_root_2_4_7_b20_b28
            · exact ok_root_2_4_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_2_4_7_b20_b30
            · exact ok_root_2_4_7_b20_b31

private theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.l T5_7.r suffix8273 = some suffix8282 := by decide +kernel

private theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.l suffix8282 = some suffix8288 := by decide +kernel

private theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_4.r T5_7.r suffix8288 = some suffix8291 := by decide +kernel

private theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.l suffix8291 = some suffix8360 := by decide +kernel

private theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.l T5_7.r suffix8360 = some suffix8364 := by decide +kernel

private theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.l suffix8364 = some suffix8365 := by decide +kernel

private theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_4.r T5_7.r suffix8365 = some suffix8366 := by decide +kernel

private theorem ok_root_2_4_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix8367 = some suffix8400 := by decide +kernel

private theorem ok_root_2_4_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix8400 = some suffix8431 := by decide +kernel

private theorem ok_root_2_4_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix8431 = some suffix8454 := by decide +kernel

private theorem ok_root_2_4_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix8454 = some suffix8475 := by decide +kernel

private theorem ok_root_2_4_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix8475 = some suffix8508 := by decide +kernel

private theorem ok_root_2_4_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix8508 = some suffix8541 := by decide +kernel

private theorem ok_root_2_4_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix8541 = some suffix8574 := by decide +kernel

private theorem ok_root_2_4_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix8574 = some suffix8607 := by decide +kernel

private theorem ok_root_2_4_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix8607 = some suffix8638 := by decide +kernel

private theorem ok_root_2_4_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix8638 = some suffix8659 := by decide +kernel

private theorem ok_root_2_4_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix8659 = some suffix8660 := by decide +kernel

private theorem ok_root_2_4_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix8660 = some suffix8661 := by decide +kernel

private theorem ok_root_2_4_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix8661 = some suffix8694 := by decide +kernel

private theorem ok_root_2_4_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix8694 = some suffix8727 := by decide +kernel

private theorem ok_root_2_4_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix8727 = some suffix8760 := by decide +kernel

private theorem ok_root_2_4_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix8760 = some suffix8792 := by decide +kernel

private theorem ok_root_2_4_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix8792 = some suffix8825 := by decide +kernel

private theorem ok_root_2_4_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix8825 = some suffix8858 := by decide +kernel

private theorem ok_root_2_4_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix8858 = some suffix8859 := by decide +kernel

private theorem ok_root_2_4_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix8859 = some suffix8882 := by decide +kernel

private theorem ok_root_2_4_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix8882 = some suffix8915 := by decide +kernel

private theorem ok_root_2_4_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_2_4_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix8948 = some suffix8981 := by decide +kernel

private theorem ok_root_2_4_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix8981 = some suffix9014 := by decide +kernel

private theorem ok_root_2_4_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix9014 = some suffix9047 := by decide +kernel

private theorem ok_root_2_4_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix9047 = some suffix9080 := by decide +kernel

private theorem ok_root_2_4_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix9080 = some suffix9081 := by decide +kernel

private theorem ok_root_2_4_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix9081 = some suffix9082 := by decide +kernel

private theorem ok_root_2_4_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix9082 = some suffix9115 := by decide +kernel

private theorem ok_root_2_4_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix9115 = some suffix9148 := by decide +kernel

private theorem ok_root_2_4_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix9148 = some suffix9181 := by decide +kernel

private theorem ok_root_2_4_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix9181 = some suffix9214 := by decide +kernel

private theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_7.l suffix8366 = some suffix9214 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_2.r T4_4.l T5_7.l suffix8367 = some suffix9214
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8792)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8400)
            · exact ok_root_2_4_7_b28_b0
            · exact ok_root_2_4_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
            · exact ok_root_2_4_7_b28_b2
            · exact ok_root_2_4_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
            · exact ok_root_2_4_7_b28_b4
            · exact ok_root_2_4_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_2_4_7_b28_b6
            · exact ok_root_2_4_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8638)
            · exact ok_root_2_4_7_b28_b8
            · exact ok_root_2_4_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8660)
            · exact ok_root_2_4_7_b28_b10
            · exact ok_root_2_4_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
            · exact ok_root_2_4_7_b28_b12
            · exact ok_root_2_4_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
            · exact ok_root_2_4_7_b28_b14
            · exact ok_root_2_4_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
            · exact ok_root_2_4_7_b28_b16
            · exact ok_root_2_4_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
            · exact ok_root_2_4_7_b28_b18
            · exact ok_root_2_4_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_2_4_7_b28_b20
            · exact ok_root_2_4_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
            · exact ok_root_2_4_7_b28_b22
            · exact ok_root_2_4_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
            · exact ok_root_2_4_7_b28_b24
            · exact ok_root_2_4_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9081)
            · exact ok_root_2_4_7_b28_b26
            · exact ok_root_2_4_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
            · exact ok_root_2_4_7_b28_b28
            · exact ok_root_2_4_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9181)
            · exact ok_root_2_4_7_b28_b30
            · exact ok_root_2_4_7_b28_b31

private theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.r T4_4.l T5_7.r suffix9214 = some suffix9249 := by decide +kernel

private theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_7.l suffix9249 = some suffix9276 := by decide +kernel

private theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.r T4_4.r T5_7.r suffix9276 = some suffix9287 := by decide +kernel

private theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_6 T2_3 T3_2 T4_4 T5_7 suffix7461 = some suffix9287 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_4 T5_7 suffix7462 = some suffix9287
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7613)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7483)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7485)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7612)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7618)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7619)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7828)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8273)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8288)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8360)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8365)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9214)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9276)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix9287 = some suffix9291 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix9291 = some suffix9292 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix9292 = some suffix9293 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix9293 = some suffix9293 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix6865 = some suffix9293 := by
  have h12 : allH [] run_root_2_4 suffix9293 = some suffix9293 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

private theorem ok_root_2_5 : run_root_2 T4_5 suffix9293 = some suffix9297 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix9297 = some suffix9297 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix9297 = some suffix9297 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix9297 = some suffix9297 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix9297 = some suffix9297 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix9297 = some suffix9299 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix9299 = some suffix9299 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix209 = some suffix9299 := by
  have h12 : allH [] run_root_2 suffix9299 = some suffix9299 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add v.v) T1_6 T2_3 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9299 = some suffix9299 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix9299 = some suffix9299 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix9299 = some suffix9301 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_3 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix9301 = some suffix9301 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix9301 = some suffix9301 := by decide +kernel

private theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix9301 = some suffix9301 := by decide +kernel

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix9301 = some suffix9301 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix9301 = some suffix9301 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix9301 = some suffix9303 := by decide +kernel

private theorem ok_root_3_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_3.l T5_6.l suffix9304 = some suffix9304 := by decide +kernel

private theorem ok_root_3_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_3.l T5_6.r suffix9304 = some suffix9305 := by decide +kernel

private theorem ok_root_3_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_3.r T5_6.l suffix9305 = some suffix9306 := by decide +kernel

private theorem ok_root_3_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_3.r T5_6.r suffix9306 = some suffix9311 := by decide +kernel

private theorem ok_root_3_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_3.l T5_6.l suffix9311 = some suffix9311 := by decide +kernel

private theorem ok_root_3_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_3.l T5_6.r suffix9311 = some suffix9311 := by decide +kernel

private theorem ok_root_3_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_3.r T5_6.l suffix9311 = some suffix9311 := by decide +kernel

private theorem ok_root_3_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_3.r T5_6.r suffix9311 = some suffix9311 := by decide +kernel

private theorem ok_root_3_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_3.l T5_6.l suffix9311 = some suffix9312 := by decide +kernel

private theorem ok_root_3_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_3.l T5_6.r suffix9312 = some suffix9313 := by decide +kernel

private theorem ok_root_3_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_3.r T5_6.l suffix9313 = some suffix9314 := by decide +kernel

private theorem ok_root_3_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_3.r T5_6.r suffix9314 = some suffix9328 := by decide +kernel

private theorem ok_root_3_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_3.l T5_6.l suffix9328 = some suffix9328 := by decide +kernel

private theorem ok_root_3_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_3.l T5_6.r suffix9328 = some suffix9328 := by decide +kernel

private theorem ok_root_3_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_3.r T5_6.l suffix9328 = some suffix9328 := by decide +kernel

private theorem ok_root_3_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_3.r T5_6.r suffix9328 = some suffix9329 := by decide +kernel

private theorem ok_root_3_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_3.l T5_6.l suffix9329 = some suffix9330 := by decide +kernel

private theorem ok_root_3_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_3.l T5_6.r suffix9330 = some suffix9331 := by decide +kernel

private theorem ok_root_3_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_3.r T5_6.l suffix9331 = some suffix9332 := by decide +kernel

private theorem ok_root_3_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_3.r T5_6.r suffix9332 = some suffix9342 := by decide +kernel

private theorem ok_root_3_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_3.l T5_6.l suffix9342 = some suffix9342 := by decide +kernel

private theorem ok_root_3_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_3.l T5_6.r suffix9342 = some suffix9342 := by decide +kernel

private theorem ok_root_3_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_3.r T5_6.l suffix9342 = some suffix9342 := by decide +kernel

private theorem ok_root_3_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_3.r T5_6.r suffix9342 = some suffix9342 := by decide +kernel

private theorem ok_root_3_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_3.l T5_6.l suffix9342 = some suffix9347 := by decide +kernel

private theorem ok_root_3_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_3.l T5_6.r suffix9347 = some suffix9357 := by decide +kernel

private theorem ok_root_3_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_3.r T5_6.l suffix9357 = some suffix9371 := by decide +kernel

private theorem ok_root_3_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_3.r T5_6.r suffix9371 = some suffix9627 := by decide +kernel

private theorem ok_root_3_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_3.l T5_6.l suffix9627 = some suffix9627 := by decide +kernel

private theorem ok_root_3_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_3.l T5_6.r suffix9627 = some suffix9627 := by decide +kernel

private theorem ok_root_3_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_3.r T5_6.l suffix9627 = some suffix9628 := by decide +kernel

private theorem ok_root_3_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_3.r T5_6.r suffix9628 = some suffix9629 := by decide +kernel

private theorem ok_root_3_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_3.v).add T5_6.v) T1_6 T2_3 T3_3 T4_3 T5_6 suffix9303 = some suffix9629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_3 T4_3 T5_6 suffix9304 = some suffix9629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9329)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9304)
            · exact ok_root_3_3_6_b0
            · exact ok_root_3_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9306)
            · exact ok_root_3_3_6_b2
            · exact ok_root_3_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_3_3_6_b4
            · exact ok_root_3_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9311)
            · exact ok_root_3_3_6_b6
            · exact ok_root_3_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9312)
            · exact ok_root_3_3_6_b8
            · exact ok_root_3_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9314)
            · exact ok_root_3_3_6_b10
            · exact ok_root_3_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
            · exact ok_root_3_3_6_b12
            · exact ok_root_3_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
            · exact ok_root_3_3_6_b14
            · exact ok_root_3_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9330)
            · exact ok_root_3_3_6_b16
            · exact ok_root_3_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_3_3_6_b18
            · exact ok_root_3_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
            · exact ok_root_3_3_6_b20
            · exact ok_root_3_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
            · exact ok_root_3_3_6_b22
            · exact ok_root_3_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
            · exact ok_root_3_3_6_b24
            · exact ok_root_3_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9371)
            · exact ok_root_3_3_6_b26
            · exact ok_root_3_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9627)
            · exact ok_root_3_3_6_b28
            · exact ok_root_3_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_3_3_6_b30
            · exact ok_root_3_3_6_b31

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix9629 = some suffix9813 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix9813 = some suffix9814 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix9301 = some suffix9814 := by
  have h12 : allH [] run_root_3_3 suffix9814 = some suffix9814 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

private noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_3 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix9814 = some suffix9814 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix9814 = some suffix9815 := by decide +kernel

private theorem ok_root_3_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.l suffix9816 = some suffix9817 := by decide +kernel

private theorem ok_root_3_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_6.r suffix9817 = some suffix9821 := by decide +kernel

private theorem ok_root_3_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.l suffix9821 = some suffix9821 := by decide +kernel

private theorem ok_root_3_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_6.r suffix9821 = some suffix9822 := by decide +kernel

private theorem ok_root_3_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.l suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_6.r suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.l suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_6.r suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.l suffix9822 = some suffix9823 := by decide +kernel

private theorem ok_root_3_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_6.r suffix9823 = some suffix9839 := by decide +kernel

private theorem ok_root_3_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.l suffix9839 = some suffix9839 := by decide +kernel

private theorem ok_root_3_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_6.r suffix9839 = some suffix9840 := by decide +kernel

private theorem ok_root_3_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.l suffix9840 = some suffix9840 := by decide +kernel

private theorem ok_root_3_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_6.r suffix9840 = some suffix9841 := by decide +kernel

private theorem ok_root_3_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.l suffix9841 = some suffix9841 := by decide +kernel

private theorem ok_root_3_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_6.r suffix9841 = some suffix9842 := by decide +kernel

private theorem ok_root_3_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.l suffix9842 = some suffix9843 := by decide +kernel

private theorem ok_root_3_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_6.r suffix9843 = some suffix9857 := by decide +kernel

private theorem ok_root_3_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.l suffix9857 = some suffix9857 := by decide +kernel

private theorem ok_root_3_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_6.r suffix9857 = some suffix9858 := by decide +kernel

private theorem ok_root_3_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.l suffix9858 = some suffix9858 := by decide +kernel

private theorem ok_root_3_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_6.r suffix9858 = some suffix9859 := by decide +kernel

private theorem ok_root_3_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.l suffix9859 = some suffix9859 := by decide +kernel

private theorem ok_root_3_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_6.r suffix9859 = some suffix9859 := by decide +kernel

private theorem ok_root_3_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.l suffix9859 = some suffix9867 := by decide +kernel

private theorem ok_root_3_4_6_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix9868 = some suffix9869 := by decide +kernel

private theorem ok_root_3_4_6_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix9869 = some suffix9902 := by decide +kernel

private theorem ok_root_3_4_6_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix9902 = some suffix9903 := by decide +kernel

private theorem ok_root_3_4_6_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix9903 = some suffix9928 := by decide +kernel

private theorem ok_root_3_4_6_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix9928 = some suffix9929 := by decide +kernel

private theorem ok_root_3_4_6_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix9929 = some suffix9930 := by decide +kernel

private theorem ok_root_3_4_6_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix9930 = some suffix9931 := by decide +kernel

private theorem ok_root_3_4_6_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix9931 = some suffix9932 := by decide +kernel

private theorem ok_root_3_4_6_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix9932 = some suffix9933 := by decide +kernel

private theorem ok_root_3_4_6_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix9933 = some suffix9966 := by decide +kernel

private theorem ok_root_3_4_6_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix9966 = some suffix9967 := by decide +kernel

private theorem ok_root_3_4_6_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix9967 = some suffix9999 := by decide +kernel

private theorem ok_root_3_4_6_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix9999 = some suffix10000 := by decide +kernel

private theorem ok_root_3_4_6_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix10000 = some suffix10031 := by decide +kernel

private theorem ok_root_3_4_6_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix10031 = some suffix10032 := by decide +kernel

private theorem ok_root_3_4_6_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix10032 = some suffix10033 := by decide +kernel

private theorem ok_root_3_4_6_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix10033 = some suffix10034 := by decide +kernel

private theorem ok_root_3_4_6_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix10034 = some suffix10067 := by decide +kernel

private theorem ok_root_3_4_6_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix10067 = some suffix10068 := by decide +kernel

private theorem ok_root_3_4_6_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix10068 = some suffix10069 := by decide +kernel

private theorem ok_root_3_4_6_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix10069 = some suffix10070 := by decide +kernel

private theorem ok_root_3_4_6_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix10070 = some suffix10071 := by decide +kernel

private theorem ok_root_3_4_6_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_3_4_6_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix10072 = some suffix10073 := by decide +kernel

private theorem ok_root_3_4_6_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix10073 = some suffix10106 := by decide +kernel

private theorem ok_root_3_4_6_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix10106 = some suffix10139 := by decide +kernel

private theorem ok_root_3_4_6_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix10139 = some suffix10140 := by decide +kernel

private theorem ok_root_3_4_6_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix10140 = some suffix10173 := by decide +kernel

private theorem ok_root_3_4_6_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix10173 = some suffix10174 := by decide +kernel

private theorem ok_root_3_4_6_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix10174 = some suffix10207 := by decide +kernel

private theorem ok_root_3_4_6_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix10207 = some suffix10208 := by decide +kernel

private theorem ok_root_3_4_6_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix10208 = some suffix10241 := by decide +kernel

private theorem ok_root_3_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.r suffix9867 = some suffix10241 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_3.l T4_4.l T5_6.r suffix9868 = some suffix10241
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
            · exact ok_root_3_4_6_b25_b0
            · exact ok_root_3_4_6_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9903)
            · exact ok_root_3_4_6_b25_b2
            · exact ok_root_3_4_6_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_3_4_6_b25_b4
            · exact ok_root_3_4_6_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
            · exact ok_root_3_4_6_b25_b6
            · exact ok_root_3_4_6_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
            · exact ok_root_3_4_6_b25_b8
            · exact ok_root_3_4_6_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_3_4_6_b25_b10
            · exact ok_root_3_4_6_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
            · exact ok_root_3_4_6_b25_b12
            · exact ok_root_3_4_6_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10032)
            · exact ok_root_3_4_6_b25_b14
            · exact ok_root_3_4_6_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10034)
            · exact ok_root_3_4_6_b25_b16
            · exact ok_root_3_4_6_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
            · exact ok_root_3_4_6_b25_b18
            · exact ok_root_3_4_6_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
            · exact ok_root_3_4_6_b25_b20
            · exact ok_root_3_4_6_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
            · exact ok_root_3_4_6_b25_b22
            · exact ok_root_3_4_6_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_3_4_6_b25_b24
            · exact ok_root_3_4_6_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_3_4_6_b25_b26
            · exact ok_root_3_4_6_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_3_4_6_b25_b28
            · exact ok_root_3_4_6_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
            · exact ok_root_3_4_6_b25_b30
            · exact ok_root_3_4_6_b25_b31

private theorem ok_root_3_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.l suffix10241 = some suffix10242 := by decide +kernel

private theorem ok_root_3_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_6.r suffix10242 = some suffix10254 := by decide +kernel

private theorem ok_root_3_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.l suffix10254 = some suffix10255 := by decide +kernel

private theorem ok_root_3_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_6.r suffix10255 = some suffix10267 := by decide +kernel

private theorem ok_root_3_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.l suffix10267 = some suffix10267 := by decide +kernel

private theorem ok_root_3_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_6.r suffix10267 = some suffix10268 := by decide +kernel

private theorem ok_root_3_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_4.v).add T5_6.v) T1_6 T2_3 T3_3 T4_4 T5_6 suffix9815 = some suffix10268 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_3 T4_4 T5_6 suffix9816 = some suffix10268
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9817)
            · exact ok_root_3_4_6_b0
            · exact ok_root_3_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9821)
            · exact ok_root_3_4_6_b2
            · exact ok_root_3_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_4_6_b4
            · exact ok_root_3_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_4_6_b6
            · exact ok_root_3_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9823)
            · exact ok_root_3_4_6_b8
            · exact ok_root_3_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
            · exact ok_root_3_4_6_b10
            · exact ok_root_3_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
            · exact ok_root_3_4_6_b12
            · exact ok_root_3_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
            · exact ok_root_3_4_6_b14
            · exact ok_root_3_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_3_4_6_b16
            · exact ok_root_3_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
            · exact ok_root_3_4_6_b18
            · exact ok_root_3_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9858)
            · exact ok_root_3_4_6_b20
            · exact ok_root_3_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9859)
            · exact ok_root_3_4_6_b22
            · exact ok_root_3_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_3_4_6_b24
            · exact ok_root_3_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_3_4_6_b26
            · exact ok_root_3_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
            · exact ok_root_3_4_6_b28
            · exact ok_root_3_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_3_4_6_b30
            · exact ok_root_3_4_6_b31

private theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_7.l suffix10269 = some suffix10282 := by decide +kernel

private theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_3.l T4_4.l T5_7.r suffix10282 = some suffix10284 := by decide +kernel

private theorem ok_root_3_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_7.l suffix10284 = some suffix10287 := by decide +kernel

private theorem ok_root_3_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_3.l T4_4.r T5_7.r suffix10287 = some suffix10288 := by decide +kernel

private theorem ok_root_3_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_7.l suffix10288 = some suffix10288 := by decide +kernel

private theorem ok_root_3_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_3.r T4_4.l T5_7.r suffix10288 = some suffix10288 := by decide +kernel

private theorem ok_root_3_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_7.l suffix10288 = some suffix10288 := by decide +kernel

private theorem ok_root_3_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_3.r T4_4.r T5_7.r suffix10288 = some suffix10288 := by decide +kernel

private theorem ok_root_3_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_7.l suffix10288 = some suffix10438 := by decide +kernel

private theorem ok_root_3_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_3.l T4_4.l T5_7.r suffix10438 = some suffix10444 := by decide +kernel

private theorem ok_root_3_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_7.l suffix10444 = some suffix10453 := by decide +kernel

private theorem ok_root_3_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_3.l T4_4.r T5_7.r suffix10453 = some suffix10457 := by decide +kernel

private theorem ok_root_3_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_7.l suffix10457 = some suffix10461 := by decide +kernel

private theorem ok_root_3_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_3.r T4_4.l T5_7.r suffix10461 = some suffix10461 := by decide +kernel

private theorem ok_root_3_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_7.l suffix10461 = some suffix10462 := by decide +kernel

private theorem ok_root_3_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_3.r T4_4.r T5_7.r suffix10462 = some suffix10463 := by decide +kernel

private theorem ok_root_3_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_7.l suffix10463 = some suffix10587 := by decide +kernel

private theorem ok_root_3_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_3.l T4_4.l T5_7.r suffix10587 = some suffix10592 := by decide +kernel

private theorem ok_root_3_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_7.l suffix10592 = some suffix10601 := by decide +kernel

private theorem ok_root_3_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_3.l T4_4.r T5_7.r suffix10601 = some suffix10604 := by decide +kernel

private theorem ok_root_3_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_7.l suffix10604 = some suffix10605 := by decide +kernel

private theorem ok_root_3_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_3.r T4_4.l T5_7.r suffix10605 = some suffix10605 := by decide +kernel

private theorem ok_root_3_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_7.l suffix10605 = some suffix10606 := by decide +kernel

private theorem ok_root_3_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_3.r T4_4.r T5_7.r suffix10606 = some suffix10607 := by decide +kernel

private theorem ok_root_3_4_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix10608 = some suffix10641 := by decide +kernel

private theorem ok_root_3_4_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix10641 = some suffix10670 := by decide +kernel

private theorem ok_root_3_4_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix10670 = some suffix10703 := by decide +kernel

private theorem ok_root_3_4_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix10703 = some suffix10736 := by decide +kernel

private theorem ok_root_3_4_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix10736 = some suffix10757 := by decide +kernel

private theorem ok_root_3_4_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix10757 = some suffix10762 := by decide +kernel

private theorem ok_root_3_4_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix10762 = some suffix10785 := by decide +kernel

private theorem ok_root_3_4_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix10785 = some suffix10802 := by decide +kernel

private theorem ok_root_3_4_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix10802 = some suffix10835 := by decide +kernel

private theorem ok_root_3_4_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix10835 = some suffix10866 := by decide +kernel

private theorem ok_root_3_4_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix10866 = some suffix10899 := by decide +kernel

private theorem ok_root_3_4_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix10899 = some suffix10932 := by decide +kernel

private theorem ok_root_3_4_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix10932 = some suffix10963 := by decide +kernel

private theorem ok_root_3_4_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix10963 = some suffix10974 := by decide +kernel

private theorem ok_root_3_4_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix10974 = some suffix11007 := by decide +kernel

private theorem ok_root_3_4_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix11007 = some suffix11038 := by decide +kernel

private theorem ok_root_3_4_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix11038 = some suffix11071 := by decide +kernel

private theorem ok_root_3_4_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix11071 = some suffix11104 := by decide +kernel

private theorem ok_root_3_4_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix11104 = some suffix11137 := by decide +kernel

private theorem ok_root_3_4_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix11137 = some suffix11170 := by decide +kernel

private theorem ok_root_3_4_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix11170 = some suffix11195 := by decide +kernel

private theorem ok_root_3_4_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix11195 = some suffix11196 := by decide +kernel

private theorem ok_root_3_4_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix11196 = some suffix11221 := by decide +kernel

private theorem ok_root_3_4_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix11221 = some suffix11246 := by decide +kernel

private theorem ok_root_3_4_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix11246 = some suffix11279 := by decide +kernel

private theorem ok_root_3_4_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix11279 = some suffix11312 := by decide +kernel

private theorem ok_root_3_4_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix11312 = some suffix11345 := by decide +kernel

private theorem ok_root_3_4_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix11345 = some suffix11378 := by decide +kernel

private theorem ok_root_3_4_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix11378 = some suffix11411 := by decide +kernel

private theorem ok_root_3_4_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix11411 = some suffix11440 := by decide +kernel

private theorem ok_root_3_4_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix11440 = some suffix11473 := by decide +kernel

private theorem ok_root_3_4_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix11473 = some suffix11506 := by decide +kernel

private theorem ok_root_3_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_7.l suffix10607 = some suffix11506 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_3.l T4_4.l T5_7.l suffix10608 = some suffix11506
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_3_4_7_b24_b0
            · exact ok_root_3_4_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10703)
            · exact ok_root_3_4_7_b24_b2
            · exact ok_root_3_4_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10757)
            · exact ok_root_3_4_7_b24_b4
            · exact ok_root_3_4_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10785)
            · exact ok_root_3_4_7_b24_b6
            · exact ok_root_3_4_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
            · exact ok_root_3_4_7_b24_b8
            · exact ok_root_3_4_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10899)
            · exact ok_root_3_4_7_b24_b10
            · exact ok_root_3_4_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
            · exact ok_root_3_4_7_b24_b12
            · exact ok_root_3_4_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11007)
            · exact ok_root_3_4_7_b24_b14
            · exact ok_root_3_4_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11170)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
            · exact ok_root_3_4_7_b24_b16
            · exact ok_root_3_4_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11137)
            · exact ok_root_3_4_7_b24_b18
            · exact ok_root_3_4_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
            · exact ok_root_3_4_7_b24_b20
            · exact ok_root_3_4_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11221)
            · exact ok_root_3_4_7_b24_b22
            · exact ok_root_3_4_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11378)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11279)
            · exact ok_root_3_4_7_b24_b24
            · exact ok_root_3_4_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11345)
            · exact ok_root_3_4_7_b24_b26
            · exact ok_root_3_4_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11411)
            · exact ok_root_3_4_7_b24_b28
            · exact ok_root_3_4_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
            · exact ok_root_3_4_7_b24_b30
            · exact ok_root_3_4_7_b24_b31

private theorem ok_root_3_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_3.l T4_4.l T5_7.r suffix11506 = some suffix11648 := by decide +kernel

private theorem ok_root_3_4_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.r.l T5_7.l.l suffix11649 = some suffix11663 := by decide +kernel

private theorem ok_root_3_4_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.r.l T5_7.l.r suffix11663 = some suffix11682 := by decide +kernel

private theorem ok_root_3_4_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.r.r T5_7.l.l suffix11682 = some suffix11682 := by decide +kernel

private theorem ok_root_3_4_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.l T4_4.r.r T5_7.l.r suffix11682 = some suffix11683 := by decide +kernel

private theorem ok_root_3_4_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.r.l T5_7.l.l suffix11683 = some suffix11688 := by decide +kernel

private theorem ok_root_3_4_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.r.l T5_7.l.r suffix11688 = some suffix11698 := by decide +kernel

private theorem ok_root_3_4_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.r.r T5_7.l.l suffix11698 = some suffix11698 := by decide +kernel

private theorem ok_root_3_4_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_3.l.r T4_4.r.r T5_7.l.r suffix11698 = some suffix11699 := by decide +kernel

private theorem ok_root_3_4_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.r.l T5_7.l.l suffix11699 = some suffix11722 := by decide +kernel

private theorem ok_root_3_4_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.r.l T5_7.l.r suffix11722 = some suffix11749 := by decide +kernel

private theorem ok_root_3_4_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.r.r T5_7.l.l suffix11749 = some suffix11750 := by decide +kernel

private theorem ok_root_3_4_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.l T4_4.r.r T5_7.l.r suffix11750 = some suffix11751 := by decide +kernel

private theorem ok_root_3_4_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.r.l T5_7.l.l suffix11751 = some suffix11775 := by decide +kernel

private theorem ok_root_3_4_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.r.l T5_7.l.r suffix11775 = some suffix11804 := by decide +kernel

private theorem ok_root_3_4_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.r.r T5_7.l.l suffix11804 = some suffix11805 := by decide +kernel

private theorem ok_root_3_4_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.r T3_3.l.r T4_4.r.r T5_7.l.r suffix11805 = some suffix11806 := by decide +kernel

private theorem ok_root_3_4_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.r.l T5_7.l.l suffix11806 = some suffix11807 := by decide +kernel

private theorem ok_root_3_4_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.r.l T5_7.l.r suffix11807 = some suffix11832 := by decide +kernel

private theorem ok_root_3_4_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.r.r T5_7.l.l suffix11832 = some suffix11833 := by decide +kernel

private theorem ok_root_3_4_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.l T4_4.r.r T5_7.l.r suffix11833 = some suffix11834 := by decide +kernel

private theorem ok_root_3_4_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.r.l T5_7.l.l suffix11834 = some suffix11835 := by decide +kernel

private theorem ok_root_3_4_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.r.l T5_7.l.r suffix11835 = some suffix11852 := by decide +kernel

private theorem ok_root_3_4_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.r.r T5_7.l.l suffix11852 = some suffix11853 := by decide +kernel

private theorem ok_root_3_4_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.l T3_3.l.r T4_4.r.r T5_7.l.r suffix11853 = some suffix11854 := by decide +kernel

private theorem ok_root_3_4_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.r.l T5_7.l.l suffix11854 = some suffix11887 := by decide +kernel

private theorem ok_root_3_4_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.r.l T5_7.l.r suffix11887 = some suffix11920 := by decide +kernel

private theorem ok_root_3_4_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.r.r T5_7.l.l suffix11920 = some suffix11921 := by decide +kernel

private theorem ok_root_3_4_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.l T4_4.r.r T5_7.l.r suffix11921 = some suffix11922 := by decide +kernel

private theorem ok_root_3_4_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.r.l T5_7.l.l suffix11922 = some suffix11955 := by decide +kernel

private theorem ok_root_3_4_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.r.l T5_7.l.r suffix11955 = some suffix11988 := by decide +kernel

private theorem ok_root_3_4_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.r.r T5_7.l.l suffix11988 = some suffix11989 := by decide +kernel

private theorem ok_root_3_4_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.r.r T3_3.l.r T4_4.r.r T5_7.l.r suffix11989 = some suffix11990 := by decide +kernel

private theorem ok_root_3_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_7.l suffix11648 = some suffix11990 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.r T3_3.l T4_4.r T5_7.l suffix11649 = some suffix11990
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11806)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11699)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11663)
            · exact ok_root_3_4_7_b26_b0
            · exact ok_root_3_4_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11682)
            · exact ok_root_3_4_7_b26_b2
            · exact ok_root_3_4_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11688)
            · exact ok_root_3_4_7_b26_b4
            · exact ok_root_3_4_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11698)
            · exact ok_root_3_4_7_b26_b6
            · exact ok_root_3_4_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11722)
            · exact ok_root_3_4_7_b26_b8
            · exact ok_root_3_4_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11750)
            · exact ok_root_3_4_7_b26_b10
            · exact ok_root_3_4_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11775)
            · exact ok_root_3_4_7_b26_b12
            · exact ok_root_3_4_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11805)
            · exact ok_root_3_4_7_b26_b14
            · exact ok_root_3_4_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11807)
            · exact ok_root_3_4_7_b26_b16
            · exact ok_root_3_4_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11833)
            · exact ok_root_3_4_7_b26_b18
            · exact ok_root_3_4_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11835)
            · exact ok_root_3_4_7_b26_b20
            · exact ok_root_3_4_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11853)
            · exact ok_root_3_4_7_b26_b22
            · exact ok_root_3_4_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_3_4_7_b26_b24
            · exact ok_root_3_4_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11921)
            · exact ok_root_3_4_7_b26_b26
            · exact ok_root_3_4_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11955)
            · exact ok_root_3_4_7_b26_b28
            · exact ok_root_3_4_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11989)
            · exact ok_root_3_4_7_b26_b30
            · exact ok_root_3_4_7_b26_b31

private theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_3.l T4_4.r T5_7.r suffix11990 = some suffix12112 := by decide +kernel

private theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_7.l suffix12112 = some suffix12155 := by decide +kernel

private theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_3.r T4_4.l T5_7.r suffix12155 = some suffix12157 := by decide +kernel

private theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_7.l suffix12157 = some suffix12205 := by decide +kernel

private theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_6.r T2_3.r T3_3.r T4_4.r T5_7.r suffix12205 = some suffix12225 := by decide +kernel

private theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_6 T2_3 T3_3 T4_4 T5_7 suffix10268 = some suffix12225 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_3 T4_4 T5_7 suffix10269 = some suffix12225
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10463)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10282)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10287)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10607)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10587)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10601)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10605)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11990)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12205)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix12225 = some suffix12231 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix12231 = some suffix12232 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix12232 = some suffix12233 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix12233 = some suffix12234 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix9814 = some suffix12234 := by
  have h12 : allH [] run_root_3_4 suffix12234 = some suffix12234 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

private theorem ok_root_3_5 : run_root_3 T4_5 suffix12234 = some suffix12251 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix12251 = some suffix12253 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix12253 = some suffix12255 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix12255 = some suffix12258 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12258 = some suffix12264 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12264 = some suffix12284 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12284 = some suffix12286 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix9299 = some suffix12286 := by
  have h12 : allH [] run_root_3 suffix12286 = some suffix12286 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12286 = some suffix12339 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12339 = some suffix12359 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12359 = some suffix12370 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12370 = some suffix12376 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12376 = some suffix12381 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12381 = some suffix12393 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12393 = some suffix12418 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12418 = some suffix12432 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_3.v) T1_6 T2_3 L3 L4 L5 suffix0 = some suffix12432 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_3 L3 L4 L5 hs_6_3 = true := by
  rw [Replay06_03.original]
  exact Replay06_03.checked
#print axioms sub2_6_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
