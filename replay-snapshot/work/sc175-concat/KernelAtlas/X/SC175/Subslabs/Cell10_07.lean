import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell10_07
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_7.v).add v.v) T1_10 T2_7 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix189 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add v.v) T1_10 T2_7 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix189 = some suffix189 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix189 = some suffix189 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix189 = some suffix189 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix189 = some suffix189 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix189 = some suffix189 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix189 = some suffix191 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix191 = some suffix274 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_7 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix274 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix275 = some suffix275 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix275 = some suffix285 := by decide +kernel

private theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.l suffix286 = some suffix313 := by decide +kernel

private theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.r suffix313 = some suffix362 := by decide +kernel

private theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.l suffix362 = some suffix373 := by decide +kernel

private theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.r suffix373 = some suffix541 := by decide +kernel

private theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.l suffix541 = some suffix542 := by decide +kernel

private theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.r suffix542 = some suffix557 := by decide +kernel

private theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.l suffix557 = some suffix558 := by decide +kernel

private theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.r suffix558 = some suffix655 := by decide +kernel

private theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.l suffix655 = some suffix666 := by decide +kernel

private theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.r suffix666 = some suffix681 := by decide +kernel

private theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.l suffix681 = some suffix682 := by decide +kernel

private theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.r suffix682 = some suffix698 := by decide +kernel

private theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.l suffix698 = some suffix699 := by decide +kernel

private theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.r suffix699 = some suffix714 := by decide +kernel

private theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.r suffix715 = some suffix741 := by decide +kernel

private theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.l suffix741 = some suffix790 := by decide +kernel

private theorem ok_root_2_7_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l suffix791 = some suffix792 := by decide +kernel

private theorem ok_root_2_7_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r suffix792 = some suffix793 := by decide +kernel

private theorem ok_root_2_7_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_2_7_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r suffix794 = some suffix795 := by decide +kernel

private theorem ok_root_2_7_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l suffix795 = some suffix796 := by decide +kernel

private theorem ok_root_2_7_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r suffix796 = some suffix797 := by decide +kernel

private theorem ok_root_2_7_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l suffix797 = some suffix798 := by decide +kernel

private theorem ok_root_2_7_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r suffix798 = some suffix815 := by decide +kernel

private theorem ok_root_2_7_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l suffix815 = some suffix816 := by decide +kernel

private theorem ok_root_2_7_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r suffix816 = some suffix817 := by decide +kernel

private theorem ok_root_2_7_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l suffix817 = some suffix818 := by decide +kernel

private theorem ok_root_2_7_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r suffix818 = some suffix851 := by decide +kernel

private theorem ok_root_2_7_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l suffix851 = some suffix852 := by decide +kernel

private theorem ok_root_2_7_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_2_7_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l suffix853 = some suffix886 := by decide +kernel

private theorem ok_root_2_7_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r suffix886 = some suffix919 := by decide +kernel

private theorem ok_root_2_7_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l suffix919 = some suffix920 := by decide +kernel

private theorem ok_root_2_7_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r suffix920 = some suffix921 := by decide +kernel

private theorem ok_root_2_7_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l suffix921 = some suffix922 := by decide +kernel

private theorem ok_root_2_7_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r suffix922 = some suffix923 := by decide +kernel

private theorem ok_root_2_7_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l suffix923 = some suffix924 := by decide +kernel

private theorem ok_root_2_7_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r suffix924 = some suffix925 := by decide +kernel

private theorem ok_root_2_7_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l suffix925 = some suffix926 := by decide +kernel

private theorem ok_root_2_7_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r suffix926 = some suffix927 := by decide +kernel

private theorem ok_root_2_7_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l suffix927 = some suffix928 := by decide +kernel

private theorem ok_root_2_7_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r suffix928 = some suffix929 := by decide +kernel

private theorem ok_root_2_7_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l suffix929 = some suffix962 := by decide +kernel

private theorem ok_root_2_7_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r suffix962 = some suffix994 := by decide +kernel

private theorem ok_root_2_7_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l suffix994 = some suffix1011 := by decide +kernel

private theorem ok_root_2_7_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r suffix1011 = some suffix1012 := by decide +kernel

private theorem ok_root_2_7_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l suffix1012 = some suffix1045 := by decide +kernel

private theorem ok_root_2_7_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r suffix1045 = some suffix1078 := by decide +kernel

private theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.r suffix790 = some suffix1078 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.r suffix791 = some suffix1078
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_7_10_b17_b0
            · exact ok_root_2_7_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_2_7_10_b17_b2
            · exact ok_root_2_7_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_7_10_b17_b4
            · exact ok_root_2_7_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
            · exact ok_root_2_7_10_b17_b6
            · exact ok_root_2_7_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_2_7_10_b17_b8
            · exact ok_root_2_7_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_2_7_10_b17_b10
            · exact ok_root_2_7_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_2_7_10_b17_b12
            · exact ok_root_2_7_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_2_7_10_b17_b14
            · exact ok_root_2_7_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_2_7_10_b17_b16
            · exact ok_root_2_7_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_2_7_10_b17_b18
            · exact ok_root_2_7_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_2_7_10_b17_b20
            · exact ok_root_2_7_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_7_10_b17_b22
            · exact ok_root_2_7_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_2_7_10_b17_b24
            · exact ok_root_2_7_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_7_10_b17_b26
            · exact ok_root_2_7_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_2_7_10_b17_b28
            · exact ok_root_2_7_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1045)
            · exact ok_root_2_7_10_b17_b30
            · exact ok_root_2_7_10_b17_b31

private theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_10.l suffix1078 = some suffix1093 := by decide +kernel

private theorem ok_root_2_7_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.l suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_2_7_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.r suffix1095 = some suffix1126 := by decide +kernel

private theorem ok_root_2_7_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.l suffix1126 = some suffix1127 := by decide +kernel

private theorem ok_root_2_7_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.r suffix1127 = some suffix1128 := by decide +kernel

private theorem ok_root_2_7_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.l suffix1128 = some suffix1159 := by decide +kernel

private theorem ok_root_2_7_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.r suffix1159 = some suffix1192 := by decide +kernel

private theorem ok_root_2_7_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.r T5_10.r.l suffix1192 = some suffix1193 := by decide +kernel

private theorem ok_root_2_7_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.r T5_10.r.r suffix1193 = some suffix1220 := by decide +kernel

private theorem ok_root_2_7_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.r.l T5_10.r.l suffix1220 = some suffix1252 := by decide +kernel

private theorem ok_root_2_7_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.r.l T5_10.r.r suffix1252 = some suffix1285 := by decide +kernel

private theorem ok_root_2_7_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.r.r T5_10.r.l suffix1285 = some suffix1286 := by decide +kernel

private theorem ok_root_2_7_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.r.r T5_10.r.r suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_2_7_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.r.l T5_10.r.l suffix1287 = some suffix1320 := by decide +kernel

private theorem ok_root_2_7_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.r.l T5_10.r.r suffix1320 = some suffix1353 := by decide +kernel

private theorem ok_root_2_7_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.r.r T5_10.r.l suffix1353 = some suffix1354 := by decide +kernel

private theorem ok_root_2_7_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.r.r T5_10.r.r suffix1354 = some suffix1387 := by decide +kernel

private theorem ok_root_2_7_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.l suffix1387 = some suffix1388 := by decide +kernel

private theorem ok_root_2_7_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.r suffix1388 = some suffix1389 := by decide +kernel

private theorem ok_root_2_7_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.l suffix1389 = some suffix1390 := by decide +kernel

private theorem ok_root_2_7_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.r suffix1390 = some suffix1391 := by decide +kernel

private theorem ok_root_2_7_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.l suffix1391 = some suffix1392 := by decide +kernel

private theorem ok_root_2_7_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.r suffix1392 = some suffix1393 := by decide +kernel

private theorem ok_root_2_7_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.r.r T5_10.r.l suffix1393 = some suffix1394 := by decide +kernel

private theorem ok_root_2_7_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.r.r T5_10.r.r suffix1394 = some suffix1395 := by decide +kernel

private theorem ok_root_2_7_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.r.l T5_10.r.l suffix1395 = some suffix1422 := by decide +kernel

private theorem ok_root_2_7_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.r.l T5_10.r.r suffix1422 = some suffix1455 := by decide +kernel

private theorem ok_root_2_7_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.r.r T5_10.r.l suffix1455 = some suffix1456 := by decide +kernel

private theorem ok_root_2_7_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.r.r T5_10.r.r suffix1456 = some suffix1457 := by decide +kernel

private theorem ok_root_2_7_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.r.l T5_10.r.l suffix1457 = some suffix1490 := by decide +kernel

private theorem ok_root_2_7_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.r.l T5_10.r.r suffix1490 = some suffix1523 := by decide +kernel

private theorem ok_root_2_7_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.r.r T5_10.r.l suffix1523 = some suffix1524 := by decide +kernel

private theorem ok_root_2_7_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.r.r T5_10.r.r suffix1524 = some suffix1557 := by decide +kernel

private theorem ok_root_2_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_10.r suffix1093 = some suffix1557 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.l T4_7.r T5_10.r suffix1094 = some suffix1557
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1387)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
            · exact ok_root_2_7_10_b19_b0
            · exact ok_root_2_7_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
            · exact ok_root_2_7_10_b19_b2
            · exact ok_root_2_7_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
            · exact ok_root_2_7_10_b19_b4
            · exact ok_root_2_7_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_2_7_10_b19_b6
            · exact ok_root_2_7_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1252)
            · exact ok_root_2_7_10_b19_b8
            · exact ok_root_2_7_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_7_10_b19_b10
            · exact ok_root_2_7_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1320)
            · exact ok_root_2_7_10_b19_b12
            · exact ok_root_2_7_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_2_7_10_b19_b14
            · exact ok_root_2_7_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
            · exact ok_root_2_7_10_b19_b16
            · exact ok_root_2_7_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_2_7_10_b19_b18
            · exact ok_root_2_7_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
            · exact ok_root_2_7_10_b19_b20
            · exact ok_root_2_7_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
            · exact ok_root_2_7_10_b19_b22
            · exact ok_root_2_7_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_2_7_10_b19_b24
            · exact ok_root_2_7_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
            · exact ok_root_2_7_10_b19_b26
            · exact ok_root_2_7_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
            · exact ok_root_2_7_10_b19_b28
            · exact ok_root_2_7_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
            · exact ok_root_2_7_10_b19_b30
            · exact ok_root_2_7_10_b19_b31

private theorem ok_root_2_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_10.l suffix1557 = some suffix1572 := by decide +kernel

private theorem ok_root_2_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_10.r suffix1572 = some suffix1681 := by decide +kernel

private theorem ok_root_2_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_10.l suffix1681 = some suffix1696 := by decide +kernel

private theorem ok_root_2_7_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1697 = some suffix1698 := by decide +kernel

private theorem ok_root_2_7_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1698 = some suffix1699 := by decide +kernel

private theorem ok_root_2_7_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1699 = some suffix1700 := by decide +kernel

private theorem ok_root_2_7_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_2_7_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_2_7_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_2_7_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_2_7_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1704 = some suffix1705 := by decide +kernel

private theorem ok_root_2_7_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1705 = some suffix1738 := by decide +kernel

private theorem ok_root_2_7_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1738 = some suffix1771 := by decide +kernel

private theorem ok_root_2_7_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1771 = some suffix1803 := by decide +kernel

private theorem ok_root_2_7_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix1803 = some suffix1836 := by decide +kernel

private theorem ok_root_2_7_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix1836 = some suffix1837 := by decide +kernel

private theorem ok_root_2_7_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix1837 = some suffix1867 := by decide +kernel

private theorem ok_root_2_7_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix1867 = some suffix1868 := by decide +kernel

private theorem ok_root_2_7_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix1868 = some suffix1901 := by decide +kernel

private theorem ok_root_2_7_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1901 = some suffix1902 := by decide +kernel

private theorem ok_root_2_7_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1902 = some suffix1903 := by decide +kernel

private theorem ok_root_2_7_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1903 = some suffix1904 := by decide +kernel

private theorem ok_root_2_7_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1904 = some suffix1905 := by decide +kernel

private theorem ok_root_2_7_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1905 = some suffix1906 := by decide +kernel

private theorem ok_root_2_7_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_2_7_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1907 = some suffix1908 := by decide +kernel

private theorem ok_root_2_7_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1908 = some suffix1909 := by decide +kernel

private theorem ok_root_2_7_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1909 = some suffix1942 := by decide +kernel

private theorem ok_root_2_7_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1942 = some suffix1975 := by decide +kernel

private theorem ok_root_2_7_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1975 = some suffix2006 := by decide +kernel

private theorem ok_root_2_7_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix2006 = some suffix2039 := by decide +kernel

private theorem ok_root_2_7_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix2039 = some suffix2040 := by decide +kernel

private theorem ok_root_2_7_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix2040 = some suffix2041 := by decide +kernel

private theorem ok_root_2_7_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix2041 = some suffix2042 := by decide +kernel

private theorem ok_root_2_7_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix2042 = some suffix2075 := by decide +kernel

private theorem ok_root_2_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_10.r suffix1696 = some suffix2075 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.r T4_7.r T5_10.r suffix1697 = some suffix2075
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1901)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
            · exact ok_root_2_7_10_b23_b0
            · exact ok_root_2_7_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
            · exact ok_root_2_7_10_b23_b2
            · exact ok_root_2_7_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
            · exact ok_root_2_7_10_b23_b4
            · exact ok_root_2_7_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_2_7_10_b23_b6
            · exact ok_root_2_7_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
            · exact ok_root_2_7_10_b23_b8
            · exact ok_root_2_7_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_2_7_10_b23_b10
            · exact ok_root_2_7_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_2_7_10_b23_b12
            · exact ok_root_2_7_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
            · exact ok_root_2_7_10_b23_b14
            · exact ok_root_2_7_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1909)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1902)
            · exact ok_root_2_7_10_b23_b16
            · exact ok_root_2_7_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_2_7_10_b23_b18
            · exact ok_root_2_7_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_2_7_10_b23_b20
            · exact ok_root_2_7_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_2_7_10_b23_b22
            · exact ok_root_2_7_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1942)
            · exact ok_root_2_7_10_b23_b24
            · exact ok_root_2_7_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2006)
            · exact ok_root_2_7_10_b23_b26
            · exact ok_root_2_7_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2040)
            · exact ok_root_2_7_10_b23_b28
            · exact ok_root_2_7_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_2_7_10_b23_b30
            · exact ok_root_2_7_10_b23_b31

private theorem ok_root_2_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_10.l suffix2075 = some suffix2243 := by decide +kernel

private theorem ok_root_2_7_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.l.l T5_10.r.l suffix2244 = some suffix2245 := by decide +kernel

private theorem ok_root_2_7_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.l.l T5_10.r.r suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_2_7_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.l.r T5_10.r.l suffix2246 = some suffix2278 := by decide +kernel

private theorem ok_root_2_7_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.l.r T5_10.r.r suffix2278 = some suffix2305 := by decide +kernel

private theorem ok_root_2_7_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.l.l T5_10.r.l suffix2305 = some suffix2336 := by decide +kernel

private theorem ok_root_2_7_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.l.l T5_10.r.r suffix2336 = some suffix2337 := by decide +kernel

private theorem ok_root_2_7_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.l.r T5_10.r.l suffix2337 = some suffix2370 := by decide +kernel

private theorem ok_root_2_7_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.l.r T5_10.r.r suffix2370 = some suffix2403 := by decide +kernel

private theorem ok_root_2_7_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.l.l T5_10.r.l suffix2403 = some suffix2404 := by decide +kernel

private theorem ok_root_2_7_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.l.l T5_10.r.r suffix2404 = some suffix2405 := by decide +kernel

private theorem ok_root_2_7_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.l.r T5_10.r.l suffix2405 = some suffix2406 := by decide +kernel

private theorem ok_root_2_7_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.l.r T5_10.r.r suffix2406 = some suffix2407 := by decide +kernel

private theorem ok_root_2_7_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.l.l T5_10.r.l suffix2407 = some suffix2408 := by decide +kernel

private theorem ok_root_2_7_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.l.l T5_10.r.r suffix2408 = some suffix2409 := by decide +kernel

private theorem ok_root_2_7_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.l.r T5_10.r.l suffix2409 = some suffix2410 := by decide +kernel

private theorem ok_root_2_7_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.l.r T5_10.r.r suffix2410 = some suffix2411 := by decide +kernel

private theorem ok_root_2_7_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.l.l T5_10.r.l suffix2411 = some suffix2442 := by decide +kernel

private theorem ok_root_2_7_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.l.l T5_10.r.r suffix2442 = some suffix2443 := by decide +kernel

private theorem ok_root_2_7_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.l.r T5_10.r.l suffix2443 = some suffix2476 := by decide +kernel

private theorem ok_root_2_7_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.l.r T5_10.r.r suffix2476 = some suffix2509 := by decide +kernel

private theorem ok_root_2_7_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.l.l T5_10.r.l suffix2509 = some suffix2542 := by decide +kernel

private theorem ok_root_2_7_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.l.l T5_10.r.r suffix2542 = some suffix2543 := by decide +kernel

private theorem ok_root_2_7_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.l.r T5_10.r.l suffix2543 = some suffix2576 := by decide +kernel

private theorem ok_root_2_7_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.l.r T5_10.r.r suffix2576 = some suffix2609 := by decide +kernel

private theorem ok_root_2_7_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.l.l T5_10.r.l suffix2609 = some suffix2610 := by decide +kernel

private theorem ok_root_2_7_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.l.l T5_10.r.r suffix2610 = some suffix2611 := by decide +kernel

private theorem ok_root_2_7_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.l.r T5_10.r.l suffix2611 = some suffix2612 := by decide +kernel

private theorem ok_root_2_7_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.l.r T5_10.r.r suffix2612 = some suffix2613 := by decide +kernel

private theorem ok_root_2_7_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.l.l T5_10.r.l suffix2613 = some suffix2640 := by decide +kernel

private theorem ok_root_2_7_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.l.l T5_10.r.r suffix2640 = some suffix2641 := by decide +kernel

private theorem ok_root_2_7_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.l.r T5_10.r.l suffix2641 = some suffix2674 := by decide +kernel

private theorem ok_root_2_7_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.l.r T5_10.r.r suffix2674 = some suffix2707 := by decide +kernel

private theorem ok_root_2_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_10.r suffix2243 = some suffix2707 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.l T4_7.l T5_10.r suffix2244 = some suffix2707
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_2_7_10_b25_b0
            · exact ok_root_2_7_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
            · exact ok_root_2_7_10_b25_b2
            · exact ok_root_2_7_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_2_7_10_b25_b4
            · exact ok_root_2_7_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_2_7_10_b25_b6
            · exact ok_root_2_7_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_2_7_10_b25_b8
            · exact ok_root_2_7_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
            · exact ok_root_2_7_10_b25_b10
            · exact ok_root_2_7_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
            · exact ok_root_2_7_10_b25_b12
            · exact ok_root_2_7_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
            · exact ok_root_2_7_10_b25_b14
            · exact ok_root_2_7_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2609)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
            · exact ok_root_2_7_10_b25_b16
            · exact ok_root_2_7_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_2_7_10_b25_b18
            · exact ok_root_2_7_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
            · exact ok_root_2_7_10_b25_b20
            · exact ok_root_2_7_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_2_7_10_b25_b22
            · exact ok_root_2_7_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
            · exact ok_root_2_7_10_b25_b24
            · exact ok_root_2_7_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_2_7_10_b25_b26
            · exact ok_root_2_7_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_2_7_10_b25_b28
            · exact ok_root_2_7_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
            · exact ok_root_2_7_10_b25_b30
            · exact ok_root_2_7_10_b25_b31

private theorem ok_root_2_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_10.l suffix2707 = some suffix2723 := by decide +kernel

private theorem ok_root_2_7_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.r.l T5_10.r.l suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_2_7_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.r.l T5_10.r.r suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_2_7_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.r.r T5_10.r.l suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_2_7_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.l T4_7.r.r T5_10.r.r suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_2_7_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.r.l T5_10.r.l suffix2728 = some suffix2761 := by decide +kernel

private theorem ok_root_2_7_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.r.l T5_10.r.r suffix2761 = some suffix2794 := by decide +kernel

private theorem ok_root_2_7_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.r.r T5_10.r.l suffix2794 = some suffix2795 := by decide +kernel

private theorem ok_root_2_7_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.l.r T4_7.r.r T5_10.r.r suffix2795 = some suffix2828 := by decide +kernel

private theorem ok_root_2_7_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.r.l T5_10.r.l suffix2828 = some suffix2829 := by decide +kernel

private theorem ok_root_2_7_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.r.l T5_10.r.r suffix2829 = some suffix2830 := by decide +kernel

private theorem ok_root_2_7_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.r.r T5_10.r.l suffix2830 = some suffix2830 := by decide +kernel

private theorem ok_root_2_7_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.l T4_7.r.r T5_10.r.r suffix2830 = some suffix2831 := by decide +kernel

private theorem ok_root_2_7_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.r.l T5_10.r.l suffix2831 = some suffix2832 := by decide +kernel

private theorem ok_root_2_7_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.r.l T5_10.r.r suffix2832 = some suffix2862 := by decide +kernel

private theorem ok_root_2_7_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.r.r T5_10.r.l suffix2862 = some suffix2863 := by decide +kernel

private theorem ok_root_2_7_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.l.r T4_7.r.r T5_10.r.r suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_2_7_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.r.l T5_10.r.l suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_2_7_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.r.l T5_10.r.r suffix2865 = some suffix2866 := by decide +kernel

private theorem ok_root_2_7_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.r.r T5_10.r.l suffix2866 = some suffix2867 := by decide +kernel

private theorem ok_root_2_7_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.l T4_7.r.r T5_10.r.r suffix2867 = some suffix2868 := by decide +kernel

private theorem ok_root_2_7_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.r.l T5_10.r.l suffix2868 = some suffix2901 := by decide +kernel

private theorem ok_root_2_7_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.r.l T5_10.r.r suffix2901 = some suffix2934 := by decide +kernel

private theorem ok_root_2_7_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.r.r T5_10.r.l suffix2934 = some suffix2964 := by decide +kernel

private theorem ok_root_2_7_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.l.r T4_7.r.r T5_10.r.r suffix2964 = some suffix2997 := by decide +kernel

private theorem ok_root_2_7_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.r.l T5_10.r.l suffix2997 = some suffix2998 := by decide +kernel

private theorem ok_root_2_7_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.r.l T5_10.r.r suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_2_7_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.r.r T5_10.r.l suffix2999 = some suffix3000 := by decide +kernel

private theorem ok_root_2_7_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.l T4_7.r.r T5_10.r.r suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_2_7_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.r.l T5_10.r.l suffix3001 = some suffix3034 := by decide +kernel

private theorem ok_root_2_7_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.r.l T5_10.r.r suffix3034 = some suffix3067 := by decide +kernel

private theorem ok_root_2_7_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.r.r T5_10.r.l suffix3067 = some suffix3068 := by decide +kernel

private theorem ok_root_2_7_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.l.r T4_7.r.r T5_10.r.r suffix3068 = some suffix3100 := by decide +kernel

private theorem ok_root_2_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_10.r suffix2723 = some suffix3100 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.l T4_7.r T5_10.r suffix2724 = some suffix3100
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
            · exact ok_root_2_7_10_b27_b0
            · exact ok_root_2_7_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
            · exact ok_root_2_7_10_b27_b2
            · exact ok_root_2_7_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
            · exact ok_root_2_7_10_b27_b4
            · exact ok_root_2_7_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
            · exact ok_root_2_7_10_b27_b6
            · exact ok_root_2_7_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
            · exact ok_root_2_7_10_b27_b8
            · exact ok_root_2_7_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2830)
            · exact ok_root_2_7_10_b27_b10
            · exact ok_root_2_7_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_2_7_10_b27_b12
            · exact ok_root_2_7_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
            · exact ok_root_2_7_10_b27_b14
            · exact ok_root_2_7_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_7_10_b27_b16
            · exact ok_root_2_7_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
            · exact ok_root_2_7_10_b27_b18
            · exact ok_root_2_7_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_2_7_10_b27_b20
            · exact ok_root_2_7_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_2_7_10_b27_b22
            · exact ok_root_2_7_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
            · exact ok_root_2_7_10_b27_b24
            · exact ok_root_2_7_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_2_7_10_b27_b26
            · exact ok_root_2_7_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_2_7_10_b27_b28
            · exact ok_root_2_7_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_2_7_10_b27_b30
            · exact ok_root_2_7_10_b27_b31

private theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.l suffix3100 = some suffix3197 := by decide +kernel

private theorem ok_root_2_7_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix3198 = some suffix3199 := by decide +kernel

private theorem ok_root_2_7_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix3199 = some suffix3200 := by decide +kernel

private theorem ok_root_2_7_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix3200 = some suffix3233 := by decide +kernel

private theorem ok_root_2_7_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix3233 = some suffix3266 := by decide +kernel

private theorem ok_root_2_7_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix3266 = some suffix3267 := by decide +kernel

private theorem ok_root_2_7_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix3267 = some suffix3268 := by decide +kernel

private theorem ok_root_2_7_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix3268 = some suffix3269 := by decide +kernel

private theorem ok_root_2_7_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_2_7_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix3270 = some suffix3271 := by decide +kernel

private theorem ok_root_2_7_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix3271 = some suffix3272 := by decide +kernel

private theorem ok_root_2_7_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix3272 = some suffix3304 := by decide +kernel

private theorem ok_root_2_7_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix3304 = some suffix3335 := by decide +kernel

private theorem ok_root_2_7_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix3335 = some suffix3336 := by decide +kernel

private theorem ok_root_2_7_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix3336 = some suffix3337 := by decide +kernel

private theorem ok_root_2_7_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix3337 = some suffix3338 := by decide +kernel

private theorem ok_root_2_7_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix3338 = some suffix3339 := by decide +kernel

private theorem ok_root_2_7_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.l suffix3339 = some suffix3340 := by decide +kernel

private theorem ok_root_2_7_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.l T5_10.r.r suffix3340 = some suffix3341 := by decide +kernel

private theorem ok_root_2_7_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.l suffix3341 = some suffix3374 := by decide +kernel

private theorem ok_root_2_7_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.l.r T5_10.r.r suffix3374 = some suffix3407 := by decide +kernel

private theorem ok_root_2_7_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.l suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_2_7_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.l T5_10.r.r suffix3408 = some suffix3409 := by decide +kernel

private theorem ok_root_2_7_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.l suffix3409 = some suffix3439 := by decide +kernel

private theorem ok_root_2_7_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.l.r T5_10.r.r suffix3439 = some suffix3440 := by decide +kernel

private theorem ok_root_2_7_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.l suffix3440 = some suffix3441 := by decide +kernel

private theorem ok_root_2_7_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.l T5_10.r.r suffix3441 = some suffix3442 := by decide +kernel

private theorem ok_root_2_7_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.l suffix3442 = some suffix3475 := by decide +kernel

private theorem ok_root_2_7_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.l.r T5_10.r.r suffix3475 = some suffix3508 := by decide +kernel

private theorem ok_root_2_7_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.l suffix3508 = some suffix3509 := by decide +kernel

private theorem ok_root_2_7_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.l T5_10.r.r suffix3509 = some suffix3510 := by decide +kernel

private theorem ok_root_2_7_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.l suffix3510 = some suffix3543 := by decide +kernel

private theorem ok_root_2_7_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.l.r T5_10.r.r suffix3543 = some suffix3576 := by decide +kernel

private theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.r suffix3197 = some suffix3576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_7.l T5_10.r suffix3198 = some suffix3576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3339)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
            · exact ok_root_2_7_10_b29_b0
            · exact ok_root_2_7_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
            · exact ok_root_2_7_10_b29_b2
            · exact ok_root_2_7_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3267)
            · exact ok_root_2_7_10_b29_b4
            · exact ok_root_2_7_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_2_7_10_b29_b6
            · exact ok_root_2_7_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_2_7_10_b29_b8
            · exact ok_root_2_7_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
            · exact ok_root_2_7_10_b29_b10
            · exact ok_root_2_7_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3336)
            · exact ok_root_2_7_10_b29_b12
            · exact ok_root_2_7_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_2_7_10_b29_b14
            · exact ok_root_2_7_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_2_7_10_b29_b16
            · exact ok_root_2_7_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_2_7_10_b29_b18
            · exact ok_root_2_7_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_2_7_10_b29_b20
            · exact ok_root_2_7_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
            · exact ok_root_2_7_10_b29_b22
            · exact ok_root_2_7_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
            · exact ok_root_2_7_10_b29_b24
            · exact ok_root_2_7_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3475)
            · exact ok_root_2_7_10_b29_b26
            · exact ok_root_2_7_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_2_7_10_b29_b28
            · exact ok_root_2_7_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_2_7_10_b29_b30
            · exact ok_root_2_7_10_b29_b31

private theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.l suffix3576 = some suffix3602 := by decide +kernel

private theorem ok_root_2_7_10_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix3603 = some suffix3636 := by decide +kernel

private theorem ok_root_2_7_10_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix3636 = some suffix3669 := by decide +kernel

private theorem ok_root_2_7_10_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix3669 = some suffix3702 := by decide +kernel

private theorem ok_root_2_7_10_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix3702 = some suffix3735 := by decide +kernel

private theorem ok_root_2_7_10_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix3735 = some suffix3736 := by decide +kernel

private theorem ok_root_2_7_10_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix3736 = some suffix3769 := by decide +kernel

private theorem ok_root_2_7_10_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix3769 = some suffix3770 := by decide +kernel

private theorem ok_root_2_7_10_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix3770 = some suffix3803 := by decide +kernel

private theorem ok_root_2_7_10_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix3803 = some suffix3836 := by decide +kernel

private theorem ok_root_2_7_10_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix3836 = some suffix3869 := by decide +kernel

private theorem ok_root_2_7_10_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix3869 = some suffix3870 := by decide +kernel

private theorem ok_root_2_7_10_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix3870 = some suffix3903 := by decide +kernel

private theorem ok_root_2_7_10_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix3903 = some suffix3904 := by decide +kernel

private theorem ok_root_2_7_10_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix3904 = some suffix3937 := by decide +kernel

private theorem ok_root_2_7_10_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix3937 = some suffix3938 := by decide +kernel

private theorem ok_root_2_7_10_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix3938 = some suffix3971 := by decide +kernel

private theorem ok_root_2_7_10_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.l suffix3971 = some suffix4004 := by decide +kernel

private theorem ok_root_2_7_10_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_10.r.r suffix4004 = some suffix4037 := by decide +kernel

private theorem ok_root_2_7_10_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.l suffix4037 = some suffix4070 := by decide +kernel

private theorem ok_root_2_7_10_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_10.r.r suffix4070 = some suffix4103 := by decide +kernel

private theorem ok_root_2_7_10_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.l suffix4103 = some suffix4136 := by decide +kernel

private theorem ok_root_2_7_10_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_10.r.r suffix4136 = some suffix4169 := by decide +kernel

private theorem ok_root_2_7_10_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.l suffix4169 = some suffix4202 := by decide +kernel

private theorem ok_root_2_7_10_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_10.r.r suffix4202 = some suffix4235 := by decide +kernel

private theorem ok_root_2_7_10_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.l suffix4235 = some suffix4268 := by decide +kernel

private theorem ok_root_2_7_10_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_10.r.r suffix4268 = some suffix4301 := by decide +kernel

private theorem ok_root_2_7_10_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.l suffix4301 = some suffix4334 := by decide +kernel

private theorem ok_root_2_7_10_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_10.r.r suffix4334 = some suffix4367 := by decide +kernel

private theorem ok_root_2_7_10_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.l suffix4367 = some suffix4400 := by decide +kernel

private theorem ok_root_2_7_10_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_10.r.r suffix4400 = some suffix4433 := by decide +kernel

private theorem ok_root_2_7_10_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.l suffix4433 = some suffix4466 := by decide +kernel

private theorem ok_root_2_7_10_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_10.r.r suffix4466 = some suffix4499 := by decide +kernel

private theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.r suffix3602 = some suffix4499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_7.r T5_10.r suffix3603 = some suffix4499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_2_7_10_b31_b0
            · exact ok_root_2_7_10_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_2_7_10_b31_b2
            · exact ok_root_2_7_10_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
            · exact ok_root_2_7_10_b31_b4
            · exact ok_root_2_7_10_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_2_7_10_b31_b6
            · exact ok_root_2_7_10_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
            · exact ok_root_2_7_10_b31_b8
            · exact ok_root_2_7_10_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
            · exact ok_root_2_7_10_b31_b10
            · exact ok_root_2_7_10_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3904)
            · exact ok_root_2_7_10_b31_b12
            · exact ok_root_2_7_10_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
            · exact ok_root_2_7_10_b31_b14
            · exact ok_root_2_7_10_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4037)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4004)
            · exact ok_root_2_7_10_b31_b16
            · exact ok_root_2_7_10_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_2_7_10_b31_b18
            · exact ok_root_2_7_10_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4136)
            · exact ok_root_2_7_10_b31_b20
            · exact ok_root_2_7_10_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4202)
            · exact ok_root_2_7_10_b31_b22
            · exact ok_root_2_7_10_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4268)
            · exact ok_root_2_7_10_b31_b24
            · exact ok_root_2_7_10_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
            · exact ok_root_2_7_10_b31_b26
            · exact ok_root_2_7_10_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_2_7_10_b31_b28
            · exact ok_root_2_7_10_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4466)
            · exact ok_root_2_7_10_b31_b30
            · exact ok_root_2_7_10_b31_b31

private theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_10 T2_7 T3_2 T4_7 T5_10 suffix285 = some suffix4499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_7 T5_10 suffix286 = some suffix4499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix313)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2243)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

private theorem ok_root_2_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.l suffix4500 = some suffix4507 := by decide +kernel

private theorem ok_root_2_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_11.r suffix4507 = some suffix4507 := by decide +kernel

private theorem ok_root_2_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.l suffix4507 = some suffix4614 := by decide +kernel

private theorem ok_root_2_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_11.r suffix4614 = some suffix4615 := by decide +kernel

private theorem ok_root_2_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.l suffix4615 = some suffix4618 := by decide +kernel

private theorem ok_root_2_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_11.r suffix4618 = some suffix4618 := by decide +kernel

private theorem ok_root_2_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.l suffix4618 = some suffix4757 := by decide +kernel

private theorem ok_root_2_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_11.r suffix4757 = some suffix4759 := by decide +kernel

private theorem ok_root_2_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.l suffix4759 = some suffix4763 := by decide +kernel

private theorem ok_root_2_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_11.r suffix4763 = some suffix4763 := by decide +kernel

private theorem ok_root_2_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.l suffix4763 = some suffix4770 := by decide +kernel

private theorem ok_root_2_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_11.r suffix4770 = some suffix4770 := by decide +kernel

private theorem ok_root_2_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.l suffix4770 = some suffix4771 := by decide +kernel

private theorem ok_root_2_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_11.r suffix4771 = some suffix4771 := by decide +kernel

private theorem ok_root_2_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.l suffix4771 = some suffix4854 := by decide +kernel

private theorem ok_root_2_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_11.r suffix4854 = some suffix4857 := by decide +kernel

private theorem ok_root_2_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.l suffix4857 = some suffix4896 := by decide +kernel

private theorem ok_root_2_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_11.r suffix4896 = some suffix4897 := by decide +kernel

private theorem ok_root_2_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.l suffix4897 = some suffix5135 := by decide +kernel

private theorem ok_root_2_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_11.r suffix5135 = some suffix5138 := by decide +kernel

private theorem ok_root_2_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.l suffix5138 = some suffix5147 := by decide +kernel

private theorem ok_root_2_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.l T5_11.r suffix5147 = some suffix5147 := by decide +kernel

private theorem ok_root_2_7_11_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix5148 = some suffix5149 := by decide +kernel

private theorem ok_root_2_7_11_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix5149 = some suffix5150 := by decide +kernel

private theorem ok_root_2_7_11_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix5150 = some suffix5171 := by decide +kernel

private theorem ok_root_2_7_11_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix5171 = some suffix5172 := by decide +kernel

private theorem ok_root_2_7_11_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix5172 = some suffix5173 := by decide +kernel

private theorem ok_root_2_7_11_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix5173 = some suffix5173 := by decide +kernel

private theorem ok_root_2_7_11_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix5173 = some suffix5174 := by decide +kernel

private theorem ok_root_2_7_11_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix5174 = some suffix5175 := by decide +kernel

private theorem ok_root_2_7_11_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix5175 = some suffix5208 := by decide +kernel

private theorem ok_root_2_7_11_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix5208 = some suffix5218 := by decide +kernel

private theorem ok_root_2_7_11_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix5218 = some suffix5251 := by decide +kernel

private theorem ok_root_2_7_11_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix5251 = some suffix5278 := by decide +kernel

private theorem ok_root_2_7_11_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix5278 = some suffix5279 := by decide +kernel

private theorem ok_root_2_7_11_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix5279 = some suffix5280 := by decide +kernel

private theorem ok_root_2_7_11_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix5280 = some suffix5313 := by decide +kernel

private theorem ok_root_2_7_11_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix5313 = some suffix5333 := by decide +kernel

private theorem ok_root_2_7_11_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix5333 = some suffix5334 := by decide +kernel

private theorem ok_root_2_7_11_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix5334 = some suffix5335 := by decide +kernel

private theorem ok_root_2_7_11_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix5335 = some suffix5336 := by decide +kernel

private theorem ok_root_2_7_11_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix5336 = some suffix5337 := by decide +kernel

private theorem ok_root_2_7_11_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix5337 = some suffix5338 := by decide +kernel

private theorem ok_root_2_7_11_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix5338 = some suffix5338 := by decide +kernel

private theorem ok_root_2_7_11_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix5338 = some suffix5339 := by decide +kernel

private theorem ok_root_2_7_11_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix5339 = some suffix5339 := by decide +kernel

private theorem ok_root_2_7_11_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix5339 = some suffix5371 := by decide +kernel

private theorem ok_root_2_7_11_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix5371 = some suffix5372 := by decide +kernel

private theorem ok_root_2_7_11_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix5372 = some suffix5405 := by decide +kernel

private theorem ok_root_2_7_11_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix5405 = some suffix5430 := by decide +kernel

private theorem ok_root_2_7_11_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix5430 = some suffix5431 := by decide +kernel

private theorem ok_root_2_7_11_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix5431 = some suffix5432 := by decide +kernel

private theorem ok_root_2_7_11_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix5432 = some suffix5464 := by decide +kernel

private theorem ok_root_2_7_11_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix5464 = some suffix5480 := by decide +kernel

private theorem ok_root_2_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.l suffix5147 = some suffix5480 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.l suffix5148 = some suffix5480
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5333)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_2_7_11_b22_b0
            · exact ok_root_2_7_11_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_2_7_11_b22_b2
            · exact ok_root_2_7_11_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
            · exact ok_root_2_7_11_b22_b4
            · exact ok_root_2_7_11_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_2_7_11_b22_b6
            · exact ok_root_2_7_11_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_2_7_11_b22_b8
            · exact ok_root_2_7_11_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5251)
            · exact ok_root_2_7_11_b22_b10
            · exact ok_root_2_7_11_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_2_7_11_b22_b12
            · exact ok_root_2_7_11_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_2_7_11_b22_b14
            · exact ok_root_2_7_11_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5334)
            · exact ok_root_2_7_11_b22_b16
            · exact ok_root_2_7_11_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_2_7_11_b22_b18
            · exact ok_root_2_7_11_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_2_7_11_b22_b20
            · exact ok_root_2_7_11_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5339)
            · exact ok_root_2_7_11_b22_b22
            · exact ok_root_2_7_11_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
            · exact ok_root_2_7_11_b22_b24
            · exact ok_root_2_7_11_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
            · exact ok_root_2_7_11_b22_b26
            · exact ok_root_2_7_11_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
            · exact ok_root_2_7_11_b22_b28
            · exact ok_root_2_7_11_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_2_7_11_b22_b30
            · exact ok_root_2_7_11_b22_b31

private theorem ok_root_2_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_7.r T5_11.r suffix5480 = some suffix5485 := by decide +kernel

private theorem ok_root_2_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.l suffix5485 = some suffix5527 := by decide +kernel

private theorem ok_root_2_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.l T5_11.r suffix5527 = some suffix5528 := by decide +kernel

private theorem ok_root_2_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.l suffix5528 = some suffix5776 := by decide +kernel

private theorem ok_root_2_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_7.r T5_11.r suffix5776 = some suffix5781 := by decide +kernel

private theorem ok_root_2_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.l suffix5781 = some suffix5798 := by decide +kernel

private theorem ok_root_2_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_7.l T5_11.r suffix5798 = some suffix5799 := by decide +kernel

private theorem ok_root_2_7_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.l suffix5800 = some suffix5833 := by decide +kernel

private theorem ok_root_2_7_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.r suffix5833 = some suffix5852 := by decide +kernel

private theorem ok_root_2_7_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.l suffix5852 = some suffix5885 := by decide +kernel

private theorem ok_root_2_7_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.r suffix5885 = some suffix5916 := by decide +kernel

private theorem ok_root_2_7_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.l suffix5916 = some suffix5948 := by decide +kernel

private theorem ok_root_2_7_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.r suffix5948 = some suffix5949 := by decide +kernel

private theorem ok_root_2_7_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.l suffix5949 = some suffix5982 := by decide +kernel

private theorem ok_root_2_7_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.r suffix5982 = some suffix6014 := by decide +kernel

private theorem ok_root_2_7_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.l suffix6014 = some suffix6046 := by decide +kernel

private theorem ok_root_2_7_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.r suffix6046 = some suffix6047 := by decide +kernel

private theorem ok_root_2_7_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.l suffix6047 = some suffix6078 := by decide +kernel

private theorem ok_root_2_7_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.r suffix6078 = some suffix6095 := by decide +kernel

private theorem ok_root_2_7_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.l suffix6095 = some suffix6127 := by decide +kernel

private theorem ok_root_2_7_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.r suffix6127 = some suffix6128 := by decide +kernel

private theorem ok_root_2_7_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.l suffix6128 = some suffix6161 := by decide +kernel

private theorem ok_root_2_7_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.r suffix6161 = some suffix6192 := by decide +kernel

private theorem ok_root_2_7_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.l suffix6192 = some suffix6225 := by decide +kernel

private theorem ok_root_2_7_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.l T5_11.l.r suffix6225 = some suffix6250 := by decide +kernel

private theorem ok_root_2_7_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.l suffix6250 = some suffix6283 := by decide +kernel

private theorem ok_root_2_7_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_7.r.r T5_11.l.r suffix6283 = some suffix6316 := by decide +kernel

private theorem ok_root_2_7_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.l suffix6316 = some suffix6349 := by decide +kernel

private theorem ok_root_2_7_11_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.l T5_11.l.r suffix6349 = some suffix6350 := by decide +kernel

private theorem ok_root_2_7_11_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.l suffix6350 = some suffix6383 := by decide +kernel

private theorem ok_root_2_7_11_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_7.r.r T5_11.l.r suffix6383 = some suffix6416 := by decide +kernel

private theorem ok_root_2_7_11_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.l suffix6416 = some suffix6449 := by decide +kernel

private theorem ok_root_2_7_11_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.l T5_11.l.r suffix6449 = some suffix6450 := by decide +kernel

private theorem ok_root_2_7_11_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.l suffix6450 = some suffix6483 := by decide +kernel

private theorem ok_root_2_7_11_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_7.r.r T5_11.l.r suffix6483 = some suffix6516 := by decide +kernel

private theorem ok_root_2_7_11_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.l suffix6516 = some suffix6549 := by decide +kernel

private theorem ok_root_2_7_11_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.l T5_11.l.r suffix6549 = some suffix6550 := by decide +kernel

private theorem ok_root_2_7_11_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.l suffix6550 = some suffix6583 := by decide +kernel

private theorem ok_root_2_7_11_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_7.r.r T5_11.l.r suffix6583 = some suffix6616 := by decide +kernel

private theorem ok_root_2_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_11.l suffix5799 = some suffix6616 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_7.r T5_11.l suffix5800 = some suffix6616
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
            · exact ok_root_2_7_11_b30_b0
            · exact ok_root_2_7_11_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
            · exact ok_root_2_7_11_b30_b2
            · exact ok_root_2_7_11_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
            · exact ok_root_2_7_11_b30_b4
            · exact ok_root_2_7_11_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5982)
            · exact ok_root_2_7_11_b30_b6
            · exact ok_root_2_7_11_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6046)
            · exact ok_root_2_7_11_b30_b8
            · exact ok_root_2_7_11_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
            · exact ok_root_2_7_11_b30_b10
            · exact ok_root_2_7_11_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6127)
            · exact ok_root_2_7_11_b30_b12
            · exact ok_root_2_7_11_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6161)
            · exact ok_root_2_7_11_b30_b14
            · exact ok_root_2_7_11_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
            · exact ok_root_2_7_11_b30_b16
            · exact ok_root_2_7_11_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6283)
            · exact ok_root_2_7_11_b30_b18
            · exact ok_root_2_7_11_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6349)
            · exact ok_root_2_7_11_b30_b20
            · exact ok_root_2_7_11_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
            · exact ok_root_2_7_11_b30_b22
            · exact ok_root_2_7_11_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6449)
            · exact ok_root_2_7_11_b30_b24
            · exact ok_root_2_7_11_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
            · exact ok_root_2_7_11_b30_b26
            · exact ok_root_2_7_11_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6549)
            · exact ok_root_2_7_11_b30_b28
            · exact ok_root_2_7_11_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
            · exact ok_root_2_7_11_b30_b30
            · exact ok_root_2_7_11_b30_b31

private theorem ok_root_2_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_7.r T5_11.r suffix6616 = some suffix6629 := by decide +kernel

private theorem ok_root_2_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_7.v).add T5_11.v) T1_10 T2_7 T3_2 T4_7 T5_11 suffix4499 = some suffix6629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_7 T5_11 suffix4500 = some suffix6629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4857)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
            · exact ok_root_2_7_11_b0
            · exact ok_root_2_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
            · exact ok_root_2_7_11_b2
            · exact ok_root_2_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4618)
            · exact ok_root_2_7_11_b4
            · exact ok_root_2_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4757)
            · exact ok_root_2_7_11_b6
            · exact ok_root_2_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_2_7_11_b8
            · exact ok_root_2_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4770)
            · exact ok_root_2_7_11_b10
            · exact ok_root_2_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4771)
            · exact ok_root_2_7_11_b12
            · exact ok_root_2_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
            · exact ok_root_2_7_11_b14
            · exact ok_root_2_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_2_7_11_b16
            · exact ok_root_2_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
            · exact ok_root_2_7_11_b18
            · exact ok_root_2_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5147)
            · exact ok_root_2_7_11_b20
            · exact ok_root_2_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
            · exact ok_root_2_7_11_b22
            · exact ok_root_2_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5781)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
            · exact ok_root_2_7_11_b24
            · exact ok_root_2_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
            · exact ok_root_2_7_11_b26
            · exact ok_root_2_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5798)
            · exact ok_root_2_7_11_b28
            · exact ok_root_2_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6616)
            · exact ok_root_2_7_11_b30
            · exact ok_root_2_7_11_b31

private theorem ok_root_2_7 : run_root_2 T4_7 suffix274 = some suffix6629 := by
  have h12 : allH [] run_root_2_7 suffix6629 = some suffix6629 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

private noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_7 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix6629 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_3 : run_root_2_8 T5_3 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix6632 = some suffix6632 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix6632 = some suffix6633 := by decide +kernel

private theorem ok_root_2_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_10.l suffix6634 = some suffix6635 := by decide +kernel

private theorem ok_root_2_8_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_10.r suffix6635 = some suffix6643 := by decide +kernel

private theorem ok_root_2_8_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_10.l suffix6643 = some suffix6643 := by decide +kernel

private theorem ok_root_2_8_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_10.r suffix6643 = some suffix6643 := by decide +kernel

private theorem ok_root_2_8_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_10.l suffix6643 = some suffix6644 := by decide +kernel

private theorem ok_root_2_8_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_10.r suffix6644 = some suffix6661 := by decide +kernel

private theorem ok_root_2_8_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_10.l suffix6661 = some suffix6661 := by decide +kernel

private theorem ok_root_2_8_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_10.r suffix6661 = some suffix6662 := by decide +kernel

private theorem ok_root_2_8_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_10.l suffix6662 = some suffix6662 := by decide +kernel

private theorem ok_root_2_8_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_10.r suffix6662 = some suffix6665 := by decide +kernel

private theorem ok_root_2_8_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_10.l suffix6665 = some suffix6665 := by decide +kernel

private theorem ok_root_2_8_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_10.r suffix6665 = some suffix6665 := by decide +kernel

private theorem ok_root_2_8_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_10.l suffix6665 = some suffix6666 := by decide +kernel

private theorem ok_root_2_8_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_10.r suffix6666 = some suffix6682 := by decide +kernel

private theorem ok_root_2_8_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_10.l suffix6682 = some suffix6682 := by decide +kernel

private theorem ok_root_2_8_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_10.r suffix6682 = some suffix6683 := by decide +kernel

private theorem ok_root_2_8_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_10.l suffix6683 = some suffix6684 := by decide +kernel

private theorem ok_root_2_8_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_10.r suffix6684 = some suffix6697 := by decide +kernel

private theorem ok_root_2_8_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_10.l suffix6697 = some suffix6697 := by decide +kernel

private theorem ok_root_2_8_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_10.r suffix6697 = some suffix6698 := by decide +kernel

private theorem ok_root_2_8_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.r T4_8.l T5_10.l suffix6698 = some suffix6699 := by decide +kernel

private theorem ok_root_2_8_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.r T4_8.l T5_10.r suffix6699 = some suffix6814 := by decide +kernel

private theorem ok_root_2_8_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.r T4_8.r T5_10.l suffix6814 = some suffix6814 := by decide +kernel

private theorem ok_root_2_8_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.r T4_8.r T5_10.r suffix6814 = some suffix6815 := by decide +kernel

private theorem ok_root_2_8_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_8.l T5_10.l suffix6815 = some suffix6816 := by decide +kernel

private theorem ok_root_2_8_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_8.l T5_10.r suffix6816 = some suffix6829 := by decide +kernel

private theorem ok_root_2_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.l suffix6829 = some suffix6829 := by decide +kernel

private theorem ok_root_2_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.r suffix6829 = some suffix6829 := by decide +kernel

private theorem ok_root_2_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.l suffix6829 = some suffix6830 := by decide +kernel

private theorem ok_root_2_8_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l suffix6831 = some suffix6832 := by decide +kernel

private theorem ok_root_2_8_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r suffix6832 = some suffix6865 := by decide +kernel

private theorem ok_root_2_8_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l suffix6865 = some suffix6866 := by decide +kernel

private theorem ok_root_2_8_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_2_8_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_2_8_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r suffix6868 = some suffix6901 := by decide +kernel

private theorem ok_root_2_8_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l suffix6901 = some suffix6902 := by decide +kernel

private theorem ok_root_2_8_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r suffix6902 = some suffix6903 := by decide +kernel

private theorem ok_root_2_8_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l suffix6903 = some suffix6904 := by decide +kernel

private theorem ok_root_2_8_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r suffix6904 = some suffix6935 := by decide +kernel

private theorem ok_root_2_8_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l suffix6935 = some suffix6935 := by decide +kernel

private theorem ok_root_2_8_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r suffix6935 = some suffix6936 := by decide +kernel

private theorem ok_root_2_8_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l suffix6936 = some suffix6937 := by decide +kernel

private theorem ok_root_2_8_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r suffix6937 = some suffix6970 := by decide +kernel

private theorem ok_root_2_8_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l suffix6970 = some suffix6971 := by decide +kernel

private theorem ok_root_2_8_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r suffix6971 = some suffix6972 := by decide +kernel

private theorem ok_root_2_8_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l suffix6972 = some suffix6973 := by decide +kernel

private theorem ok_root_2_8_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r suffix6973 = some suffix7006 := by decide +kernel

private theorem ok_root_2_8_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l suffix7006 = some suffix7007 := by decide +kernel

private theorem ok_root_2_8_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r suffix7007 = some suffix7008 := by decide +kernel

private theorem ok_root_2_8_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l suffix7008 = some suffix7009 := by decide +kernel

private theorem ok_root_2_8_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r suffix7009 = some suffix7042 := by decide +kernel

private theorem ok_root_2_8_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l suffix7042 = some suffix7043 := by decide +kernel

private theorem ok_root_2_8_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r suffix7043 = some suffix7072 := by decide +kernel

private theorem ok_root_2_8_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l suffix7072 = some suffix7073 := by decide +kernel

private theorem ok_root_2_8_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r suffix7073 = some suffix7106 := by decide +kernel

private theorem ok_root_2_8_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l suffix7106 = some suffix7107 := by decide +kernel

private theorem ok_root_2_8_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r suffix7107 = some suffix7108 := by decide +kernel

private theorem ok_root_2_8_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l suffix7108 = some suffix7109 := by decide +kernel

private theorem ok_root_2_8_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r suffix7109 = some suffix7142 := by decide +kernel

private theorem ok_root_2_8_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l suffix7142 = some suffix7143 := by decide +kernel

private theorem ok_root_2_8_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r suffix7143 = some suffix7176 := by decide +kernel

private theorem ok_root_2_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.r suffix6830 = some suffix7176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.r suffix6831 = some suffix7176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6972)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6832)
            · exact ok_root_2_8_10_b29_b0
            · exact ok_root_2_8_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
            · exact ok_root_2_8_10_b29_b2
            · exact ok_root_2_8_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_2_8_10_b29_b4
            · exact ok_root_2_8_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
            · exact ok_root_2_8_10_b29_b6
            · exact ok_root_2_8_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_2_8_10_b29_b8
            · exact ok_root_2_8_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
            · exact ok_root_2_8_10_b29_b10
            · exact ok_root_2_8_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6937)
            · exact ok_root_2_8_10_b29_b12
            · exact ok_root_2_8_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
            · exact ok_root_2_8_10_b29_b14
            · exact ok_root_2_8_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
            · exact ok_root_2_8_10_b29_b16
            · exact ok_root_2_8_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7007)
            · exact ok_root_2_8_10_b29_b18
            · exact ok_root_2_8_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7009)
            · exact ok_root_2_8_10_b29_b20
            · exact ok_root_2_8_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
            · exact ok_root_2_8_10_b29_b22
            · exact ok_root_2_8_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
            · exact ok_root_2_8_10_b29_b24
            · exact ok_root_2_8_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_2_8_10_b29_b26
            · exact ok_root_2_8_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7109)
            · exact ok_root_2_8_10_b29_b28
            · exact ok_root_2_8_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_2_8_10_b29_b30
            · exact ok_root_2_8_10_b29_b31

private theorem ok_root_2_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.l suffix7176 = some suffix7176 := by decide +kernel

private theorem ok_root_2_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.r suffix7176 = some suffix7181 := by decide +kernel

private theorem ok_root_2_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_8.v).add T5_10.v) T1_10 T2_7 T3_2 T4_8 T5_10 suffix6633 = some suffix7181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_8 T5_10 suffix6634 = some suffix7181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6683)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
            · exact ok_root_2_8_10_b0
            · exact ok_root_2_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
            · exact ok_root_2_8_10_b2
            · exact ok_root_2_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_2_8_10_b4
            · exact ok_root_2_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_2_8_10_b6
            · exact ok_root_2_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
            · exact ok_root_2_8_10_b8
            · exact ok_root_2_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
            · exact ok_root_2_8_10_b10
            · exact ok_root_2_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6666)
            · exact ok_root_2_8_10_b12
            · exact ok_root_2_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_2_8_10_b14
            · exact ok_root_2_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6684)
            · exact ok_root_2_8_10_b16
            · exact ok_root_2_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
            · exact ok_root_2_8_10_b18
            · exact ok_root_2_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6699)
            · exact ok_root_2_8_10_b20
            · exact ok_root_2_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_2_8_10_b22
            · exact ok_root_2_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_2_8_10_b24
            · exact ok_root_2_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_2_8_10_b26
            · exact ok_root_2_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
            · exact ok_root_2_8_10_b28
            · exact ok_root_2_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_2_8_10_b30
            · exact ok_root_2_8_10_b31

private theorem ok_root_2_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.l suffix7182 = some suffix7202 := by decide +kernel

private theorem ok_root_2_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.r suffix7202 = some suffix7203 := by decide +kernel

private theorem ok_root_2_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.l suffix7203 = some suffix7204 := by decide +kernel

private theorem ok_root_2_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.r suffix7204 = some suffix7204 := by decide +kernel

private theorem ok_root_2_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.l suffix7204 = some suffix7326 := by decide +kernel

private theorem ok_root_2_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.r suffix7326 = some suffix7330 := by decide +kernel

private theorem ok_root_2_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.l suffix7330 = some suffix7333 := by decide +kernel

private theorem ok_root_2_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.r suffix7333 = some suffix7334 := by decide +kernel

private theorem ok_root_2_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.l suffix7334 = some suffix7336 := by decide +kernel

private theorem ok_root_2_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.r suffix7336 = some suffix7336 := by decide +kernel

private theorem ok_root_2_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.l suffix7336 = some suffix7336 := by decide +kernel

private theorem ok_root_2_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.r suffix7336 = some suffix7336 := by decide +kernel

private theorem ok_root_2_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.l suffix7336 = some suffix7478 := by decide +kernel

private theorem ok_root_2_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.r suffix7478 = some suffix7484 := by decide +kernel

private theorem ok_root_2_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.l suffix7484 = some suffix7489 := by decide +kernel

private theorem ok_root_2_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.r suffix7489 = some suffix7491 := by decide +kernel

private theorem ok_root_2_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.l suffix7491 = some suffix7539 := by decide +kernel

private theorem ok_root_2_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.r suffix7539 = some suffix7540 := by decide +kernel

private theorem ok_root_2_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.l suffix7540 = some suffix7541 := by decide +kernel

private theorem ok_root_2_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.r suffix7541 = some suffix7541 := by decide +kernel

private theorem ok_root_2_8_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.l suffix7542 = some suffix7543 := by decide +kernel

private theorem ok_root_2_8_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.r suffix7543 = some suffix7544 := by decide +kernel

private theorem ok_root_2_8_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.l suffix7544 = some suffix7545 := by decide +kernel

private theorem ok_root_2_8_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.r suffix7545 = some suffix7546 := by decide +kernel

private theorem ok_root_2_8_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.l suffix7546 = some suffix7547 := by decide +kernel

private theorem ok_root_2_8_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.r suffix7547 = some suffix7548 := by decide +kernel

private theorem ok_root_2_8_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.l suffix7548 = some suffix7549 := by decide +kernel

private theorem ok_root_2_8_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.r suffix7549 = some suffix7550 := by decide +kernel

private theorem ok_root_2_8_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.l suffix7550 = some suffix7583 := by decide +kernel

private theorem ok_root_2_8_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.r suffix7583 = some suffix7612 := by decide +kernel

private theorem ok_root_2_8_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.l suffix7612 = some suffix7629 := by decide +kernel

private theorem ok_root_2_8_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.r suffix7629 = some suffix7639 := by decide +kernel

private theorem ok_root_2_8_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_8.l.l T5_11.l.l suffix7639 = some suffix7672 := by decide +kernel

private theorem ok_root_2_8_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_8.l.l T5_11.l.r suffix7672 = some suffix7699 := by decide +kernel

private theorem ok_root_2_8_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_8.l.r T5_11.l.l suffix7699 = some suffix7724 := by decide +kernel

private theorem ok_root_2_8_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.r T4_8.l.r T5_11.l.r suffix7724 = some suffix7743 := by decide +kernel

private theorem ok_root_2_8_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.l suffix7743 = some suffix7744 := by decide +kernel

private theorem ok_root_2_8_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.r suffix7744 = some suffix7745 := by decide +kernel

private theorem ok_root_2_8_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.l suffix7745 = some suffix7746 := by decide +kernel

private theorem ok_root_2_8_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.r suffix7746 = some suffix7746 := by decide +kernel

private theorem ok_root_2_8_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.l suffix7746 = some suffix7747 := by decide +kernel

private theorem ok_root_2_8_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.r suffix7747 = some suffix7748 := by decide +kernel

private theorem ok_root_2_8_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.l suffix7748 = some suffix7749 := by decide +kernel

private theorem ok_root_2_8_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.r suffix7749 = some suffix7749 := by decide +kernel

private theorem ok_root_2_8_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.l suffix7749 = some suffix7782 := by decide +kernel

private theorem ok_root_2_8_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.r suffix7782 = some suffix7806 := by decide +kernel

private theorem ok_root_2_8_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.l suffix7806 = some suffix7807 := by decide +kernel

private theorem ok_root_2_8_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.r suffix7807 = some suffix7812 := by decide +kernel

private theorem ok_root_2_8_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_8.l.l T5_11.l.l suffix7812 = some suffix7845 := by decide +kernel

private theorem ok_root_2_8_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_8.l.l T5_11.l.r suffix7845 = some suffix7868 := by decide +kernel

private theorem ok_root_2_8_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_8.l.r T5_11.l.l suffix7868 = some suffix7869 := by decide +kernel

private theorem ok_root_2_8_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.l.r T3_2.r.r T4_8.l.r T5_11.l.r suffix7869 = some suffix7883 := by decide +kernel

private theorem ok_root_2_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_8.l T5_11.l suffix7541 = some suffix7883 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.r T4_8.l T5_11.l suffix7542 = some suffix7883
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7743)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7550)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7543)
            · exact ok_root_2_8_11_b20_b0
            · exact ok_root_2_8_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_2_8_11_b20_b2
            · exact ok_root_2_8_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
            · exact ok_root_2_8_11_b20_b4
            · exact ok_root_2_8_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7549)
            · exact ok_root_2_8_11_b20_b6
            · exact ok_root_2_8_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7583)
            · exact ok_root_2_8_11_b20_b8
            · exact ok_root_2_8_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
            · exact ok_root_2_8_11_b20_b10
            · exact ok_root_2_8_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
            · exact ok_root_2_8_11_b20_b12
            · exact ok_root_2_8_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_2_8_11_b20_b14
            · exact ok_root_2_8_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7744)
            · exact ok_root_2_8_11_b20_b16
            · exact ok_root_2_8_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7746)
            · exact ok_root_2_8_11_b20_b18
            · exact ok_root_2_8_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7747)
            · exact ok_root_2_8_11_b20_b20
            · exact ok_root_2_8_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7749)
            · exact ok_root_2_8_11_b20_b22
            · exact ok_root_2_8_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
            · exact ok_root_2_8_11_b20_b24
            · exact ok_root_2_8_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7807)
            · exact ok_root_2_8_11_b20_b26
            · exact ok_root_2_8_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_2_8_11_b20_b28
            · exact ok_root_2_8_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7869)
            · exact ok_root_2_8_11_b20_b30
            · exact ok_root_2_8_11_b20_b31

private theorem ok_root_2_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_8.l T5_11.r suffix7883 = some suffix7892 := by decide +kernel

private theorem ok_root_2_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.r T4_8.r T5_11.l suffix7892 = some suffix7901 := by decide +kernel

private theorem ok_root_2_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.r T4_8.r T5_11.r suffix7901 = some suffix7904 := by decide +kernel

private theorem ok_root_2_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_8.l T5_11.l suffix7904 = some suffix7947 := by decide +kernel

private theorem ok_root_2_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_8.l T5_11.r suffix7947 = some suffix7951 := by decide +kernel

private theorem ok_root_2_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_11.l suffix7951 = some suffix7952 := by decide +kernel

private theorem ok_root_2_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_11.r suffix7952 = some suffix7952 := by decide +kernel

private theorem ok_root_2_8_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.l suffix7953 = some suffix7986 := by decide +kernel

private theorem ok_root_2_8_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.r suffix7986 = some suffix8017 := by decide +kernel

private theorem ok_root_2_8_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.l suffix8017 = some suffix8042 := by decide +kernel

private theorem ok_root_2_8_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.r suffix8042 = some suffix8059 := by decide +kernel

private theorem ok_root_2_8_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.l suffix8059 = some suffix8092 := by decide +kernel

private theorem ok_root_2_8_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.r suffix8092 = some suffix8125 := by decide +kernel

private theorem ok_root_2_8_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.l suffix8125 = some suffix8158 := by decide +kernel

private theorem ok_root_2_8_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.r suffix8158 = some suffix8191 := by decide +kernel

private theorem ok_root_2_8_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.l suffix8191 = some suffix8220 := by decide +kernel

private theorem ok_root_2_8_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.r suffix8220 = some suffix8231 := by decide +kernel

private theorem ok_root_2_8_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.l suffix8231 = some suffix8232 := by decide +kernel

private theorem ok_root_2_8_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.r suffix8232 = some suffix8237 := by decide +kernel

private theorem ok_root_2_8_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.l suffix8237 = some suffix8270 := by decide +kernel

private theorem ok_root_2_8_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.r suffix8270 = some suffix8301 := by decide +kernel

private theorem ok_root_2_8_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.l suffix8301 = some suffix8334 := by decide +kernel

private theorem ok_root_2_8_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.r suffix8334 = some suffix8363 := by decide +kernel

private theorem ok_root_2_8_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.l suffix8363 = some suffix8396 := by decide +kernel

private theorem ok_root_2_8_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_11.l.r suffix8396 = some suffix8429 := by decide +kernel

private theorem ok_root_2_8_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.l suffix8429 = some suffix8454 := by decide +kernel

private theorem ok_root_2_8_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_11.l.r suffix8454 = some suffix8477 := by decide +kernel

private theorem ok_root_2_8_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.l suffix8477 = some suffix8510 := by decide +kernel

private theorem ok_root_2_8_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_11.l.r suffix8510 = some suffix8543 := by decide +kernel

private theorem ok_root_2_8_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.l suffix8543 = some suffix8576 := by decide +kernel

private theorem ok_root_2_8_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_11.l.r suffix8576 = some suffix8609 := by decide +kernel

private theorem ok_root_2_8_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.l suffix8609 = some suffix8642 := by decide +kernel

private theorem ok_root_2_8_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_11.l.r suffix8642 = some suffix8673 := by decide +kernel

private theorem ok_root_2_8_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.l suffix8673 = some suffix8698 := by decide +kernel

private theorem ok_root_2_8_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_11.l.r suffix8698 = some suffix8719 := by decide +kernel

private theorem ok_root_2_8_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.l suffix8719 = some suffix8752 := by decide +kernel

private theorem ok_root_2_8_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_11.l.r suffix8752 = some suffix8785 := by decide +kernel

private theorem ok_root_2_8_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.l suffix8785 = some suffix8818 := by decide +kernel

private theorem ok_root_2_8_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_11.l.r suffix8818 = some suffix8851 := by decide +kernel

private theorem ok_root_2_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_11.l suffix7952 = some suffix8851 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_8.l T5_11.l suffix7953 = some suffix8851
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8363)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7986)
            · exact ok_root_2_8_11_b28_b0
            · exact ok_root_2_8_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8042)
            · exact ok_root_2_8_11_b28_b2
            · exact ok_root_2_8_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8092)
            · exact ok_root_2_8_11_b28_b4
            · exact ok_root_2_8_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8158)
            · exact ok_root_2_8_11_b28_b6
            · exact ok_root_2_8_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8220)
            · exact ok_root_2_8_11_b28_b8
            · exact ok_root_2_8_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_2_8_11_b28_b10
            · exact ok_root_2_8_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8270)
            · exact ok_root_2_8_11_b28_b12
            · exact ok_root_2_8_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_2_8_11_b28_b14
            · exact ok_root_2_8_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8396)
            · exact ok_root_2_8_11_b28_b16
            · exact ok_root_2_8_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
            · exact ok_root_2_8_11_b28_b18
            · exact ok_root_2_8_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8510)
            · exact ok_root_2_8_11_b28_b20
            · exact ok_root_2_8_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8576)
            · exact ok_root_2_8_11_b28_b22
            · exact ok_root_2_8_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
            · exact ok_root_2_8_11_b28_b24
            · exact ok_root_2_8_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8698)
            · exact ok_root_2_8_11_b28_b26
            · exact ok_root_2_8_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
            · exact ok_root_2_8_11_b28_b28
            · exact ok_root_2_8_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_2_8_11_b28_b30
            · exact ok_root_2_8_11_b28_b31

private theorem ok_root_2_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_11.r suffix8851 = some suffix9001 := by decide +kernel

private theorem ok_root_2_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_11.l suffix9001 = some suffix9125 := by decide +kernel

private theorem ok_root_2_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_11.r suffix9125 = some suffix9138 := by decide +kernel

private theorem ok_root_2_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_8.v).add T5_11.v) T1_10 T2_7 T3_2 T4_8 T5_11 suffix7181 = some suffix9138 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_8 T5_11 suffix7182 = some suffix9138
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_2_8_11_b0
            · exact ok_root_2_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_2_8_11_b2
            · exact ok_root_2_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7326)
            · exact ok_root_2_8_11_b4
            · exact ok_root_2_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
            · exact ok_root_2_8_11_b6
            · exact ok_root_2_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
            · exact ok_root_2_8_11_b8
            · exact ok_root_2_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7336)
            · exact ok_root_2_8_11_b10
            · exact ok_root_2_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
            · exact ok_root_2_8_11_b12
            · exact ok_root_2_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7489)
            · exact ok_root_2_8_11_b14
            · exact ok_root_2_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7904)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7539)
            · exact ok_root_2_8_11_b16
            · exact ok_root_2_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7541)
            · exact ok_root_2_8_11_b18
            · exact ok_root_2_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7883)
            · exact ok_root_2_8_11_b20
            · exact ok_root_2_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7901)
            · exact ok_root_2_8_11_b22
            · exact ok_root_2_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_2_8_11_b24
            · exact ok_root_2_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_2_8_11_b26
            · exact ok_root_2_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
            · exact ok_root_2_8_11_b28
            · exact ok_root_2_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_2_8_11_b30
            · exact ok_root_2_8_11_b31

private theorem ok_root_2_8 : run_root_2 T4_8 suffix6629 = some suffix9138 := by
  have h12 : allH [] run_root_2_8 suffix9138 = some suffix9138 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

private theorem ok_root_2_9 : run_root_2 T4_9 suffix9138 = some suffix9142 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix189 = some suffix9142 := by
  have h12 : allH [] run_root_2 suffix9142 = some suffix9142 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add v.v) T1_10 T2_7 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix9142 = some suffix9142 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix9142 = some suffix9145 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_7 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix9145 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix9146 = some suffix9146 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix9146 = some suffix9149 := by decide +kernel

private theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.l suffix9150 = some suffix9151 := by decide +kernel

private theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_10.r suffix9151 = some suffix9152 := by decide +kernel

private theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.l suffix9152 = some suffix9153 := by decide +kernel

private theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_10.r suffix9153 = some suffix9154 := by decide +kernel

private theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.l suffix9154 = some suffix9154 := by decide +kernel

private theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_10.r suffix9154 = some suffix9154 := by decide +kernel

private theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.l suffix9154 = some suffix9154 := by decide +kernel

private theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_10.r suffix9154 = some suffix9154 := by decide +kernel

private theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.l suffix9154 = some suffix9155 := by decide +kernel

private theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_10.r suffix9155 = some suffix9156 := by decide +kernel

private theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.l suffix9156 = some suffix9157 := by decide +kernel

private theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_10.r suffix9157 = some suffix9171 := by decide +kernel

private theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.l suffix9171 = some suffix9171 := by decide +kernel

private theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_10.r suffix9171 = some suffix9171 := by decide +kernel

private theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.l suffix9171 = some suffix9171 := by decide +kernel

private theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_10.r suffix9171 = some suffix9172 := by decide +kernel

private theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.l suffix9172 = some suffix9173 := by decide +kernel

private theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_10.r suffix9173 = some suffix9174 := by decide +kernel

private theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.l suffix9174 = some suffix9175 := by decide +kernel

private theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_10.r suffix9175 = some suffix9186 := by decide +kernel

private theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.l suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_3_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_10.r suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_3_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.l suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_3_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_10.r suffix9186 = some suffix9186 := by decide +kernel

private theorem ok_root_3_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.l suffix9186 = some suffix9187 := by decide +kernel

private theorem ok_root_3_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_10.r suffix9187 = some suffix9198 := by decide +kernel

private theorem ok_root_3_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.l suffix9198 = some suffix9212 := by decide +kernel

private theorem ok_root_3_7_10_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix9213 = some suffix9214 := by decide +kernel

private theorem ok_root_3_7_10_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix9214 = some suffix9215 := by decide +kernel

private theorem ok_root_3_7_10_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix9215 = some suffix9216 := by decide +kernel

private theorem ok_root_3_7_10_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix9216 = some suffix9249 := by decide +kernel

private theorem ok_root_3_7_10_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix9249 = some suffix9250 := by decide +kernel

private theorem ok_root_3_7_10_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix9250 = some suffix9251 := by decide +kernel

private theorem ok_root_3_7_10_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix9251 = some suffix9252 := by decide +kernel

private theorem ok_root_3_7_10_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix9252 = some suffix9253 := by decide +kernel

private theorem ok_root_3_7_10_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix9253 = some suffix9254 := by decide +kernel

private theorem ok_root_3_7_10_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix9254 = some suffix9255 := by decide +kernel

private theorem ok_root_3_7_10_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix9255 = some suffix9256 := by decide +kernel

private theorem ok_root_3_7_10_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix9256 = some suffix9289 := by decide +kernel

private theorem ok_root_3_7_10_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix9289 = some suffix9290 := by decide +kernel

private theorem ok_root_3_7_10_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix9290 = some suffix9291 := by decide +kernel

private theorem ok_root_3_7_10_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix9291 = some suffix9292 := by decide +kernel

private theorem ok_root_3_7_10_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix9292 = some suffix9293 := by decide +kernel

private theorem ok_root_3_7_10_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix9293 = some suffix9294 := by decide +kernel

private theorem ok_root_3_7_10_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix9294 = some suffix9295 := by decide +kernel

private theorem ok_root_3_7_10_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix9295 = some suffix9296 := by decide +kernel

private theorem ok_root_3_7_10_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix9296 = some suffix9329 := by decide +kernel

private theorem ok_root_3_7_10_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix9329 = some suffix9330 := by decide +kernel

private theorem ok_root_3_7_10_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix9330 = some suffix9331 := by decide +kernel

private theorem ok_root_3_7_10_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix9331 = some suffix9332 := by decide +kernel

private theorem ok_root_3_7_10_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix9332 = some suffix9333 := by decide +kernel

private theorem ok_root_3_7_10_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix9333 = some suffix9366 := by decide +kernel

private theorem ok_root_3_7_10_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix9366 = some suffix9399 := by decide +kernel

private theorem ok_root_3_7_10_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix9399 = some suffix9432 := by decide +kernel

private theorem ok_root_3_7_10_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix9432 = some suffix9465 := by decide +kernel

private theorem ok_root_3_7_10_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix9465 = some suffix9466 := by decide +kernel

private theorem ok_root_3_7_10_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix9466 = some suffix9467 := by decide +kernel

private theorem ok_root_3_7_10_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix9467 = some suffix9468 := by decide +kernel

private theorem ok_root_3_7_10_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix9468 = some suffix9501 := by decide +kernel

private theorem ok_root_3_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.r suffix9212 = some suffix9501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_7.r T5_10.r suffix9213 = some suffix9501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9214)
            · exact ok_root_3_7_10_b27_b0
            · exact ok_root_3_7_10_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
            · exact ok_root_3_7_10_b27_b2
            · exact ok_root_3_7_10_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_7_10_b27_b4
            · exact ok_root_3_7_10_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_3_7_10_b27_b6
            · exact ok_root_3_7_10_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9254)
            · exact ok_root_3_7_10_b27_b8
            · exact ok_root_3_7_10_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_3_7_10_b27_b10
            · exact ok_root_3_7_10_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9290)
            · exact ok_root_3_7_10_b27_b12
            · exact ok_root_3_7_10_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9292)
            · exact ok_root_3_7_10_b27_b14
            · exact ok_root_3_7_10_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9333)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
            · exact ok_root_3_7_10_b27_b16
            · exact ok_root_3_7_10_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
            · exact ok_root_3_7_10_b27_b18
            · exact ok_root_3_7_10_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9330)
            · exact ok_root_3_7_10_b27_b20
            · exact ok_root_3_7_10_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9332)
            · exact ok_root_3_7_10_b27_b22
            · exact ok_root_3_7_10_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9366)
            · exact ok_root_3_7_10_b27_b24
            · exact ok_root_3_7_10_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9432)
            · exact ok_root_3_7_10_b27_b26
            · exact ok_root_3_7_10_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9466)
            · exact ok_root_3_7_10_b27_b28
            · exact ok_root_3_7_10_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9468)
            · exact ok_root_3_7_10_b27_b30
            · exact ok_root_3_7_10_b27_b31

private theorem ok_root_3_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.l suffix9501 = some suffix9501 := by decide +kernel

private theorem ok_root_3_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_10.r suffix9501 = some suffix9501 := by decide +kernel

private theorem ok_root_3_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.l suffix9501 = some suffix9502 := by decide +kernel

private theorem ok_root_3_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_10.r suffix9502 = some suffix9503 := by decide +kernel

private theorem ok_root_3_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add T5_10.v) T1_10 T2_7 T3_3 T4_7 T5_10 suffix9149 = some suffix9503 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_7 T5_10 suffix9150 = some suffix9503
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_3_7_10_b0
            · exact ok_root_3_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
            · exact ok_root_3_7_10_b2
            · exact ok_root_3_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_3_7_10_b4
            · exact ok_root_3_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
            · exact ok_root_3_7_10_b6
            · exact ok_root_3_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_3_7_10_b8
            · exact ok_root_3_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_3_7_10_b10
            · exact ok_root_3_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
            · exact ok_root_3_7_10_b12
            · exact ok_root_3_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9171)
            · exact ok_root_3_7_10_b14
            · exact ok_root_3_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9173)
            · exact ok_root_3_7_10_b16
            · exact ok_root_3_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9175)
            · exact ok_root_3_7_10_b18
            · exact ok_root_3_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_3_7_10_b20
            · exact ok_root_3_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
            · exact ok_root_3_7_10_b22
            · exact ok_root_3_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_3_7_10_b24
            · exact ok_root_3_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9212)
            · exact ok_root_3_7_10_b26
            · exact ok_root_3_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9501)
            · exact ok_root_3_7_10_b28
            · exact ok_root_3_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9502)
            · exact ok_root_3_7_10_b30
            · exact ok_root_3_7_10_b31

private theorem ok_root_3_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.l suffix9504 = some suffix9504 := by decide +kernel

private theorem ok_root_3_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.l T5_11.r suffix9504 = some suffix9504 := by decide +kernel

private theorem ok_root_3_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.l suffix9504 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_7.r T5_11.r suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.l suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.l T5_11.r suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.l suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_7.r T5_11.r suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.l suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.l T5_11.r suffix9509 = some suffix9509 := by decide +kernel

private theorem ok_root_3_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.l suffix9509 = some suffix9519 := by decide +kernel

private theorem ok_root_3_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_7.r T5_11.r suffix9519 = some suffix9520 := by decide +kernel

private theorem ok_root_3_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.l suffix9520 = some suffix9520 := by decide +kernel

private theorem ok_root_3_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.l T5_11.r suffix9520 = some suffix9520 := by decide +kernel

private theorem ok_root_3_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.l suffix9520 = some suffix9521 := by decide +kernel

private theorem ok_root_3_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_7.r T5_11.r suffix9521 = some suffix9521 := by decide +kernel

private theorem ok_root_3_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.l suffix9521 = some suffix9521 := by decide +kernel

private theorem ok_root_3_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.l T5_11.r suffix9521 = some suffix9521 := by decide +kernel

private theorem ok_root_3_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.l suffix9521 = some suffix9530 := by decide +kernel

private theorem ok_root_3_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_7.r T5_11.r suffix9530 = some suffix9531 := by decide +kernel

private theorem ok_root_3_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.l suffix9531 = some suffix9531 := by decide +kernel

private theorem ok_root_3_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.l T5_11.r suffix9531 = some suffix9531 := by decide +kernel

private theorem ok_root_3_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.l suffix9531 = some suffix9531 := by decide +kernel

private theorem ok_root_3_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_7.r T5_11.r suffix9531 = some suffix9531 := by decide +kernel

private theorem ok_root_3_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.l suffix9531 = some suffix9534 := by decide +kernel

private theorem ok_root_3_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.l T5_11.r suffix9534 = some suffix9534 := by decide +kernel

private theorem ok_root_3_7_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l suffix9535 = some suffix9536 := by decide +kernel

private theorem ok_root_3_7_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r suffix9536 = some suffix9537 := by decide +kernel

private theorem ok_root_3_7_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l suffix9537 = some suffix9570 := by decide +kernel

private theorem ok_root_3_7_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r suffix9570 = some suffix9590 := by decide +kernel

private theorem ok_root_3_7_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l suffix9590 = some suffix9591 := by decide +kernel

private theorem ok_root_3_7_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r suffix9591 = some suffix9591 := by decide +kernel

private theorem ok_root_3_7_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l suffix9591 = some suffix9592 := by decide +kernel

private theorem ok_root_3_7_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r suffix9592 = some suffix9593 := by decide +kernel

private theorem ok_root_3_7_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l suffix9593 = some suffix9594 := by decide +kernel

private theorem ok_root_3_7_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r suffix9594 = some suffix9595 := by decide +kernel

private theorem ok_root_3_7_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l suffix9595 = some suffix9628 := by decide +kernel

private theorem ok_root_3_7_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r suffix9628 = some suffix9651 := by decide +kernel

private theorem ok_root_3_7_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l suffix9651 = some suffix9652 := by decide +kernel

private theorem ok_root_3_7_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r suffix9652 = some suffix9652 := by decide +kernel

private theorem ok_root_3_7_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l suffix9652 = some suffix9653 := by decide +kernel

private theorem ok_root_3_7_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r suffix9653 = some suffix9654 := by decide +kernel

private theorem ok_root_3_7_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.l suffix9654 = some suffix9655 := by decide +kernel

private theorem ok_root_3_7_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.l T5_11.l.r suffix9655 = some suffix9656 := by decide +kernel

private theorem ok_root_3_7_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.l suffix9656 = some suffix9689 := by decide +kernel

private theorem ok_root_3_7_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_7.r.r T5_11.l.r suffix9689 = some suffix9712 := by decide +kernel

private theorem ok_root_3_7_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.l suffix9712 = some suffix9713 := by decide +kernel

private theorem ok_root_3_7_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.l T5_11.l.r suffix9713 = some suffix9713 := by decide +kernel

private theorem ok_root_3_7_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.l suffix9713 = some suffix9714 := by decide +kernel

private theorem ok_root_3_7_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_7.r.r T5_11.l.r suffix9714 = some suffix9715 := by decide +kernel

private theorem ok_root_3_7_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.l suffix9715 = some suffix9716 := by decide +kernel

private theorem ok_root_3_7_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.l T5_11.l.r suffix9716 = some suffix9717 := by decide +kernel

private theorem ok_root_3_7_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.l suffix9717 = some suffix9750 := by decide +kernel

private theorem ok_root_3_7_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_7.r.r T5_11.l.r suffix9750 = some suffix9783 := by decide +kernel

private theorem ok_root_3_7_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.l suffix9783 = some suffix9784 := by decide +kernel

private theorem ok_root_3_7_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.l T5_11.l.r suffix9784 = some suffix9784 := by decide +kernel

private theorem ok_root_3_7_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.l suffix9784 = some suffix9815 := by decide +kernel

private theorem ok_root_3_7_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_7.r.r T5_11.l.r suffix9815 = some suffix9816 := by decide +kernel

private theorem ok_root_3_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.l suffix9534 = some suffix9816 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.l suffix9535 = some suffix9816
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9536)
            · exact ok_root_3_7_11_b26_b0
            · exact ok_root_3_7_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
            · exact ok_root_3_7_11_b26_b2
            · exact ok_root_3_7_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
            · exact ok_root_3_7_11_b26_b4
            · exact ok_root_3_7_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
            · exact ok_root_3_7_11_b26_b6
            · exact ok_root_3_7_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9594)
            · exact ok_root_3_7_11_b26_b8
            · exact ok_root_3_7_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9628)
            · exact ok_root_3_7_11_b26_b10
            · exact ok_root_3_7_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9652)
            · exact ok_root_3_7_11_b26_b12
            · exact ok_root_3_7_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9653)
            · exact ok_root_3_7_11_b26_b14
            · exact ok_root_3_7_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9655)
            · exact ok_root_3_7_11_b26_b16
            · exact ok_root_3_7_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9689)
            · exact ok_root_3_7_11_b26_b18
            · exact ok_root_3_7_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
            · exact ok_root_3_7_11_b26_b20
            · exact ok_root_3_7_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_3_7_11_b26_b22
            · exact ok_root_3_7_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_3_7_11_b26_b24
            · exact ok_root_3_7_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9750)
            · exact ok_root_3_7_11_b26_b26
            · exact ok_root_3_7_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
            · exact ok_root_3_7_11_b26_b28
            · exact ok_root_3_7_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9815)
            · exact ok_root_3_7_11_b26_b30
            · exact ok_root_3_7_11_b26_b31

private theorem ok_root_3_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_7.r T5_11.r suffix9816 = some suffix9822 := by decide +kernel

private theorem ok_root_3_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.l suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.l T5_11.r suffix9822 = some suffix9822 := by decide +kernel

private theorem ok_root_3_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.l suffix9822 = some suffix9826 := by decide +kernel

private theorem ok_root_3_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_7.r T5_11.r suffix9826 = some suffix9826 := by decide +kernel

private theorem ok_root_3_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_7.v).add T5_11.v) T1_10 T2_7 T3_3 T4_7 T5_11 suffix9503 = some suffix9826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_7 T5_11 suffix9504 = some suffix9826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9504)
            · exact ok_root_3_7_11_b0
            · exact ok_root_3_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b2
            · exact ok_root_3_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b4
            · exact ok_root_3_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b6
            · exact ok_root_3_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_3_7_11_b8
            · exact ok_root_3_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
            · exact ok_root_3_7_11_b10
            · exact ok_root_3_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_3_7_11_b12
            · exact ok_root_3_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
            · exact ok_root_3_7_11_b14
            · exact ok_root_3_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9521)
            · exact ok_root_3_7_11_b16
            · exact ok_root_3_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
            · exact ok_root_3_7_11_b18
            · exact ok_root_3_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_7_11_b20
            · exact ok_root_3_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9531)
            · exact ok_root_3_7_11_b22
            · exact ok_root_3_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9534)
            · exact ok_root_3_7_11_b24
            · exact ok_root_3_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_3_7_11_b26
            · exact ok_root_3_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_3_7_11_b28
            · exact ok_root_3_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9826)
            · exact ok_root_3_7_11_b30
            · exact ok_root_3_7_11_b31

private theorem ok_root_3_7 : run_root_3 T4_7 suffix9145 = some suffix9826 := by
  have h12 : allH [] run_root_3_7 suffix9826 = some suffix9826 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

private noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_8.v).add v.v) T1_10 T2_7 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix9826 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix9832 = some suffix9832 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix9832 = some suffix9833 := by decide +kernel

private theorem ok_root_3_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.l suffix9834 = some suffix9834 := by decide +kernel

private theorem ok_root_3_8_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_10.r suffix9834 = some suffix9835 := by decide +kernel

private theorem ok_root_3_8_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.l suffix9835 = some suffix9835 := by decide +kernel

private theorem ok_root_3_8_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_10.r suffix9835 = some suffix9836 := by decide +kernel

private theorem ok_root_3_8_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.l suffix9836 = some suffix9836 := by decide +kernel

private theorem ok_root_3_8_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_10.r suffix9836 = some suffix9836 := by decide +kernel

private theorem ok_root_3_8_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.l suffix9836 = some suffix9836 := by decide +kernel

private theorem ok_root_3_8_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_10.r suffix9836 = some suffix9836 := by decide +kernel

private theorem ok_root_3_8_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.l suffix9836 = some suffix9837 := by decide +kernel

private theorem ok_root_3_8_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_10.r suffix9837 = some suffix9852 := by decide +kernel

private theorem ok_root_3_8_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.l suffix9852 = some suffix9852 := by decide +kernel

private theorem ok_root_3_8_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_10.r suffix9852 = some suffix9853 := by decide +kernel

private theorem ok_root_3_8_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.l suffix9853 = some suffix9853 := by decide +kernel

private theorem ok_root_3_8_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_10.r suffix9853 = some suffix9854 := by decide +kernel

private theorem ok_root_3_8_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.l suffix9854 = some suffix9854 := by decide +kernel

private theorem ok_root_3_8_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_10.r suffix9854 = some suffix9855 := by decide +kernel

private theorem ok_root_3_8_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.l suffix9855 = some suffix9855 := by decide +kernel

private theorem ok_root_3_8_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_10.r suffix9855 = some suffix9865 := by decide +kernel

private theorem ok_root_3_8_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.l suffix9865 = some suffix9865 := by decide +kernel

private theorem ok_root_3_8_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_10.r suffix9865 = some suffix9866 := by decide +kernel

private theorem ok_root_3_8_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.l suffix9866 = some suffix9866 := by decide +kernel

private theorem ok_root_3_8_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_10.r suffix9866 = some suffix9867 := by decide +kernel

private theorem ok_root_3_8_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.l suffix9867 = some suffix9867 := by decide +kernel

private theorem ok_root_3_8_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_10.r suffix9867 = some suffix9867 := by decide +kernel

private theorem ok_root_3_8_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.l suffix9867 = some suffix9868 := by decide +kernel

private theorem ok_root_3_8_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix9869 = some suffix9870 := by decide +kernel

private theorem ok_root_3_8_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix9870 = some suffix9903 := by decide +kernel

private theorem ok_root_3_8_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix9903 = some suffix9904 := by decide +kernel

private theorem ok_root_3_8_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix9904 = some suffix9929 := by decide +kernel

private theorem ok_root_3_8_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix9929 = some suffix9930 := by decide +kernel

private theorem ok_root_3_8_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix9930 = some suffix9931 := by decide +kernel

private theorem ok_root_3_8_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix9931 = some suffix9932 := by decide +kernel

private theorem ok_root_3_8_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix9932 = some suffix9933 := by decide +kernel

private theorem ok_root_3_8_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix9933 = some suffix9934 := by decide +kernel

private theorem ok_root_3_8_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix9934 = some suffix9967 := by decide +kernel

private theorem ok_root_3_8_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix9967 = some suffix9968 := by decide +kernel

private theorem ok_root_3_8_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix9968 = some suffix10000 := by decide +kernel

private theorem ok_root_3_8_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix10000 = some suffix10001 := by decide +kernel

private theorem ok_root_3_8_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_3_8_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix10002 = some suffix10003 := by decide +kernel

private theorem ok_root_3_8_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix10003 = some suffix10004 := by decide +kernel

private theorem ok_root_3_8_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix10004 = some suffix10005 := by decide +kernel

private theorem ok_root_3_8_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix10005 = some suffix10038 := by decide +kernel

private theorem ok_root_3_8_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix10038 = some suffix10039 := by decide +kernel

private theorem ok_root_3_8_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix10039 = some suffix10068 := by decide +kernel

private theorem ok_root_3_8_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix10068 = some suffix10069 := by decide +kernel

private theorem ok_root_3_8_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix10069 = some suffix10070 := by decide +kernel

private theorem ok_root_3_8_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix10070 = some suffix10071 := by decide +kernel

private theorem ok_root_3_8_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix10071 = some suffix10072 := by decide +kernel

private theorem ok_root_3_8_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix10072 = some suffix10073 := by decide +kernel

private theorem ok_root_3_8_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix10073 = some suffix10106 := by decide +kernel

private theorem ok_root_3_8_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix10106 = some suffix10107 := by decide +kernel

private theorem ok_root_3_8_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix10107 = some suffix10140 := by decide +kernel

private theorem ok_root_3_8_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_3_8_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix10141 = some suffix10174 := by decide +kernel

private theorem ok_root_3_8_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix10174 = some suffix10175 := by decide +kernel

private theorem ok_root_3_8_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix10175 = some suffix10207 := by decide +kernel

private theorem ok_root_3_8_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.r suffix9868 = some suffix10207 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_8.l T5_10.r suffix9869 = some suffix10207
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10004)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
            · exact ok_root_3_8_10_b25_b0
            · exact ok_root_3_8_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_3_8_10_b25_b2
            · exact ok_root_3_8_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
            · exact ok_root_3_8_10_b25_b4
            · exact ok_root_3_8_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9932)
            · exact ok_root_3_8_10_b25_b6
            · exact ok_root_3_8_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9934)
            · exact ok_root_3_8_10_b25_b8
            · exact ok_root_3_8_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_3_8_10_b25_b10
            · exact ok_root_3_8_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_3_8_10_b25_b12
            · exact ok_root_3_8_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10003)
            · exact ok_root_3_8_10_b25_b14
            · exact ok_root_3_8_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10005)
            · exact ok_root_3_8_10_b25_b16
            · exact ok_root_3_8_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10039)
            · exact ok_root_3_8_10_b25_b18
            · exact ok_root_3_8_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
            · exact ok_root_3_8_10_b25_b20
            · exact ok_root_3_8_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10071)
            · exact ok_root_3_8_10_b25_b22
            · exact ok_root_3_8_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10073)
            · exact ok_root_3_8_10_b25_b24
            · exact ok_root_3_8_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
            · exact ok_root_3_8_10_b25_b26
            · exact ok_root_3_8_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_3_8_10_b25_b28
            · exact ok_root_3_8_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_3_8_10_b25_b30
            · exact ok_root_3_8_10_b25_b31

private theorem ok_root_3_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.l suffix10207 = some suffix10207 := by decide +kernel

private theorem ok_root_3_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_10.r suffix10207 = some suffix10217 := by decide +kernel

private theorem ok_root_3_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.l suffix10217 = some suffix10218 := by decide +kernel

private theorem ok_root_3_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_10.r suffix10218 = some suffix10229 := by decide +kernel

private theorem ok_root_3_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.l suffix10229 = some suffix10229 := by decide +kernel

private theorem ok_root_3_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_10.r suffix10229 = some suffix10232 := by decide +kernel

private theorem ok_root_3_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_8.v).add T5_10.v) T1_10 T2_7 T3_3 T4_8 T5_10 suffix9833 = some suffix10232 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_8 T5_10 suffix9834 = some suffix10232
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9834)
            · exact ok_root_3_8_10_b0
            · exact ok_root_3_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
            · exact ok_root_3_8_10_b2
            · exact ok_root_3_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_8_10_b4
            · exact ok_root_3_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
            · exact ok_root_3_8_10_b6
            · exact ok_root_3_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9837)
            · exact ok_root_3_8_10_b8
            · exact ok_root_3_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9852)
            · exact ok_root_3_8_10_b10
            · exact ok_root_3_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9853)
            · exact ok_root_3_8_10_b12
            · exact ok_root_3_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
            · exact ok_root_3_8_10_b14
            · exact ok_root_3_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
            · exact ok_root_3_8_10_b16
            · exact ok_root_3_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9865)
            · exact ok_root_3_8_10_b18
            · exact ok_root_3_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9866)
            · exact ok_root_3_8_10_b20
            · exact ok_root_3_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9867)
            · exact ok_root_3_8_10_b22
            · exact ok_root_3_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9868)
            · exact ok_root_3_8_10_b24
            · exact ok_root_3_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
            · exact ok_root_3_8_10_b26
            · exact ok_root_3_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10218)
            · exact ok_root_3_8_10_b28
            · exact ok_root_3_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
            · exact ok_root_3_8_10_b30
            · exact ok_root_3_8_10_b31

private theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.l suffix10233 = some suffix10244 := by decide +kernel

private theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.l T5_11.r suffix10244 = some suffix10246 := by decide +kernel

private theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.l suffix10246 = some suffix10249 := by decide +kernel

private theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.l T4_8.r T5_11.r suffix10249 = some suffix10250 := by decide +kernel

private theorem ok_root_3_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.l suffix10250 = some suffix10251 := by decide +kernel

private theorem ok_root_3_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.l T5_11.r suffix10251 = some suffix10251 := by decide +kernel

private theorem ok_root_3_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.l suffix10251 = some suffix10252 := by decide +kernel

private theorem ok_root_3_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_3.r T4_8.r T5_11.r suffix10252 = some suffix10253 := by decide +kernel

private theorem ok_root_3_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.l suffix10253 = some suffix10288 := by decide +kernel

private theorem ok_root_3_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.l T5_11.r suffix10288 = some suffix10295 := by decide +kernel

private theorem ok_root_3_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.l suffix10295 = some suffix10304 := by decide +kernel

private theorem ok_root_3_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.l T4_8.r T5_11.r suffix10304 = some suffix10309 := by decide +kernel

private theorem ok_root_3_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.l suffix10309 = some suffix10313 := by decide +kernel

private theorem ok_root_3_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.l T5_11.r suffix10313 = some suffix10314 := by decide +kernel

private theorem ok_root_3_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.l suffix10314 = some suffix10317 := by decide +kernel

private theorem ok_root_3_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_3.r T4_8.r T5_11.r suffix10317 = some suffix10318 := by decide +kernel

private theorem ok_root_3_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.l suffix10318 = some suffix10345 := by decide +kernel

private theorem ok_root_3_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.l T5_11.r suffix10345 = some suffix10350 := by decide +kernel

private theorem ok_root_3_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.l suffix10350 = some suffix10356 := by decide +kernel

private theorem ok_root_3_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.l T4_8.r T5_11.r suffix10356 = some suffix10359 := by decide +kernel

private theorem ok_root_3_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.l suffix10359 = some suffix10360 := by decide +kernel

private theorem ok_root_3_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.l T5_11.r suffix10360 = some suffix10360 := by decide +kernel

private theorem ok_root_3_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.l suffix10360 = some suffix10361 := by decide +kernel

private theorem ok_root_3_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_3.r T4_8.r T5_11.r suffix10361 = some suffix10362 := by decide +kernel

private theorem ok_root_3_8_11_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10363 = some suffix10396 := by decide +kernel

private theorem ok_root_3_8_11_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10396 = some suffix10428 := by decide +kernel

private theorem ok_root_3_8_11_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10428 = some suffix10461 := by decide +kernel

private theorem ok_root_3_8_11_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10461 = some suffix10494 := by decide +kernel

private theorem ok_root_3_8_11_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10494 = some suffix10495 := by decide +kernel

private theorem ok_root_3_8_11_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10495 = some suffix10496 := by decide +kernel

private theorem ok_root_3_8_11_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10496 = some suffix10519 := by decide +kernel

private theorem ok_root_3_8_11_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10519 = some suffix10540 := by decide +kernel

private theorem ok_root_3_8_11_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10540 = some suffix10573 := by decide +kernel

private theorem ok_root_3_8_11_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10573 = some suffix10606 := by decide +kernel

private theorem ok_root_3_8_11_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix10606 = some suffix10639 := by decide +kernel

private theorem ok_root_3_8_11_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix10639 = some suffix10672 := by decide +kernel

private theorem ok_root_3_8_11_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix10672 = some suffix10705 := by decide +kernel

private theorem ok_root_3_8_11_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix10705 = some suffix10726 := by decide +kernel

private theorem ok_root_3_8_11_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix10726 = some suffix10759 := by decide +kernel

private theorem ok_root_3_8_11_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix10759 = some suffix10790 := by decide +kernel

private theorem ok_root_3_8_11_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10790 = some suffix10823 := by decide +kernel

private theorem ok_root_3_8_11_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10823 = some suffix10856 := by decide +kernel

private theorem ok_root_3_8_11_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10856 = some suffix10889 := by decide +kernel

private theorem ok_root_3_8_11_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10889 = some suffix10922 := by decide +kernel

private theorem ok_root_3_8_11_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10922 = some suffix10923 := by decide +kernel

private theorem ok_root_3_8_11_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10923 = some suffix10924 := by decide +kernel

private theorem ok_root_3_8_11_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10924 = some suffix10925 := by decide +kernel

private theorem ok_root_3_8_11_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10925 = some suffix10948 := by decide +kernel

private theorem ok_root_3_8_11_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10948 = some suffix10981 := by decide +kernel

private theorem ok_root_3_8_11_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10981 = some suffix11014 := by decide +kernel

private theorem ok_root_3_8_11_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix11014 = some suffix11047 := by decide +kernel

private theorem ok_root_3_8_11_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix11047 = some suffix11080 := by decide +kernel

private theorem ok_root_3_8_11_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix11080 = some suffix11113 := by decide +kernel

private theorem ok_root_3_8_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix11113 = some suffix11144 := by decide +kernel

private theorem ok_root_3_8_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix11144 = some suffix11177 := by decide +kernel

private theorem ok_root_3_8_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix11177 = some suffix11210 := by decide +kernel

private theorem ok_root_3_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.l suffix10362 = some suffix11210 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.l suffix10363 = some suffix11210
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
            · exact ok_root_3_8_11_b24_b0
            · exact ok_root_3_8_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
            · exact ok_root_3_8_11_b24_b2
            · exact ok_root_3_8_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
            · exact ok_root_3_8_11_b24_b4
            · exact ok_root_3_8_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10519)
            · exact ok_root_3_8_11_b24_b6
            · exact ok_root_3_8_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10573)
            · exact ok_root_3_8_11_b24_b8
            · exact ok_root_3_8_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
            · exact ok_root_3_8_11_b24_b10
            · exact ok_root_3_8_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10705)
            · exact ok_root_3_8_11_b24_b12
            · exact ok_root_3_8_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_3_8_11_b24_b14
            · exact ok_root_3_8_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10823)
            · exact ok_root_3_8_11_b24_b16
            · exact ok_root_3_8_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10889)
            · exact ok_root_3_8_11_b24_b18
            · exact ok_root_3_8_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_3_8_11_b24_b20
            · exact ok_root_3_8_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
            · exact ok_root_3_8_11_b24_b22
            · exact ok_root_3_8_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10981)
            · exact ok_root_3_8_11_b24_b24
            · exact ok_root_3_8_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11047)
            · exact ok_root_3_8_11_b24_b26
            · exact ok_root_3_8_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
            · exact ok_root_3_8_11_b24_b28
            · exact ok_root_3_8_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
            · exact ok_root_3_8_11_b24_b30
            · exact ok_root_3_8_11_b24_b31

private theorem ok_root_3_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_8.l T5_11.r suffix11210 = some suffix11419 := by decide +kernel

private theorem ok_root_3_8_11_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l suffix11420 = some suffix11434 := by decide +kernel

private theorem ok_root_3_8_11_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r suffix11434 = some suffix11453 := by decide +kernel

private theorem ok_root_3_8_11_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.l suffix11453 = some suffix11453 := by decide +kernel

private theorem ok_root_3_8_11_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.r suffix11453 = some suffix11454 := by decide +kernel

private theorem ok_root_3_8_11_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.l suffix11454 = some suffix11459 := by decide +kernel

private theorem ok_root_3_8_11_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.r suffix11459 = some suffix11468 := by decide +kernel

private theorem ok_root_3_8_11_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.l suffix11468 = some suffix11468 := by decide +kernel

private theorem ok_root_3_8_11_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.r suffix11468 = some suffix11469 := by decide +kernel

private theorem ok_root_3_8_11_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.l suffix11469 = some suffix11492 := by decide +kernel

private theorem ok_root_3_8_11_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.r suffix11492 = some suffix11519 := by decide +kernel

private theorem ok_root_3_8_11_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.l suffix11519 = some suffix11520 := by decide +kernel

private theorem ok_root_3_8_11_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.r suffix11520 = some suffix11521 := by decide +kernel

private theorem ok_root_3_8_11_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.l suffix11521 = some suffix11543 := by decide +kernel

private theorem ok_root_3_8_11_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.r suffix11543 = some suffix11573 := by decide +kernel

private theorem ok_root_3_8_11_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.l suffix11573 = some suffix11574 := by decide +kernel

private theorem ok_root_3_8_11_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.r suffix11574 = some suffix11575 := by decide +kernel

private theorem ok_root_3_8_11_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.l suffix11575 = some suffix11594 := by decide +kernel

private theorem ok_root_3_8_11_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.l T5_11.l.r suffix11594 = some suffix11614 := by decide +kernel

private theorem ok_root_3_8_11_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.l suffix11614 = some suffix11615 := by decide +kernel

private theorem ok_root_3_8_11_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.l T4_8.r.r T5_11.l.r suffix11615 = some suffix11616 := by decide +kernel

private theorem ok_root_3_8_11_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.l suffix11616 = some suffix11617 := by decide +kernel

private theorem ok_root_3_8_11_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.r.l T5_11.l.r suffix11617 = some suffix11629 := by decide +kernel

private theorem ok_root_3_8_11_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.l suffix11629 = some suffix11629 := by decide +kernel

private theorem ok_root_3_8_11_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.l T3_3.l.r T4_8.r.r T5_11.l.r suffix11629 = some suffix11630 := by decide +kernel

private theorem ok_root_3_8_11_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.l suffix11630 = some suffix11663 := by decide +kernel

private theorem ok_root_3_8_11_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.r.l T5_11.l.r suffix11663 = some suffix11696 := by decide +kernel

private theorem ok_root_3_8_11_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.l suffix11696 = some suffix11697 := by decide +kernel

private theorem ok_root_3_8_11_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.l T4_8.r.r T5_11.l.r suffix11697 = some suffix11704 := by decide +kernel

private theorem ok_root_3_8_11_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.l suffix11704 = some suffix11735 := by decide +kernel

private theorem ok_root_3_8_11_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.r.l T5_11.l.r suffix11735 = some suffix11768 := by decide +kernel

private theorem ok_root_3_8_11_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.l suffix11768 = some suffix11769 := by decide +kernel

private theorem ok_root_3_8_11_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_10.r.r T2_7.r.r T3_3.l.r T4_8.r.r T5_11.l.r suffix11769 = some suffix11780 := by decide +kernel

private theorem ok_root_3_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_11.l suffix11419 = some suffix11780 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_3.l T4_8.r T5_11.l suffix11420 = some suffix11780
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11434)
            · exact ok_root_3_8_11_b26_b0
            · exact ok_root_3_8_11_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11453)
            · exact ok_root_3_8_11_b26_b2
            · exact ok_root_3_8_11_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11459)
            · exact ok_root_3_8_11_b26_b4
            · exact ok_root_3_8_11_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
            · exact ok_root_3_8_11_b26_b6
            · exact ok_root_3_8_11_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11492)
            · exact ok_root_3_8_11_b26_b8
            · exact ok_root_3_8_11_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11520)
            · exact ok_root_3_8_11_b26_b10
            · exact ok_root_3_8_11_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11543)
            · exact ok_root_3_8_11_b26_b12
            · exact ok_root_3_8_11_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11574)
            · exact ok_root_3_8_11_b26_b14
            · exact ok_root_3_8_11_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11594)
            · exact ok_root_3_8_11_b26_b16
            · exact ok_root_3_8_11_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11615)
            · exact ok_root_3_8_11_b26_b18
            · exact ok_root_3_8_11_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11617)
            · exact ok_root_3_8_11_b26_b20
            · exact ok_root_3_8_11_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11629)
            · exact ok_root_3_8_11_b26_b22
            · exact ok_root_3_8_11_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11663)
            · exact ok_root_3_8_11_b26_b24
            · exact ok_root_3_8_11_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11697)
            · exact ok_root_3_8_11_b26_b26
            · exact ok_root_3_8_11_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
            · exact ok_root_3_8_11_b26_b28
            · exact ok_root_3_8_11_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11769)
            · exact ok_root_3_8_11_b26_b30
            · exact ok_root_3_8_11_b26_b31

private theorem ok_root_3_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.l T4_8.r T5_11.r suffix11780 = some suffix11898 := by decide +kernel

private theorem ok_root_3_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_11.l suffix11898 = some suffix11967 := by decide +kernel

private theorem ok_root_3_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_8.l T5_11.r suffix11967 = some suffix11972 := by decide +kernel

private theorem ok_root_3_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_11.l suffix11972 = some suffix12037 := by decide +kernel

private theorem ok_root_3_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.r T3_3.r T4_8.r T5_11.r suffix12037 = some suffix12058 := by decide +kernel

private theorem ok_root_3_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_3.v).add T4_8.v).add T5_11.v) T1_10 T2_7 T3_3 T4_8 T5_11 suffix10232 = some suffix12058 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_3 T4_8 T5_11 suffix10233 = some suffix12058
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10318)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10244)
            · exact ok_root_3_8_11_b0
            · exact ok_root_3_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10249)
            · exact ok_root_3_8_11_b2
            · exact ok_root_3_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
            · exact ok_root_3_8_11_b4
            · exact ok_root_3_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
            · exact ok_root_3_8_11_b6
            · exact ok_root_3_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_3_8_11_b8
            · exact ok_root_3_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10304)
            · exact ok_root_3_8_11_b10
            · exact ok_root_3_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10313)
            · exact ok_root_3_8_11_b12
            · exact ok_root_3_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10317)
            · exact ok_root_3_8_11_b14
            · exact ok_root_3_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10345)
            · exact ok_root_3_8_11_b16
            · exact ok_root_3_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10356)
            · exact ok_root_3_8_11_b18
            · exact ok_root_3_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
            · exact ok_root_3_8_11_b20
            · exact ok_root_3_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
            · exact ok_root_3_8_11_b22
            · exact ok_root_3_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11898)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
            · exact ok_root_3_8_11_b24
            · exact ok_root_3_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11780)
            · exact ok_root_3_8_11_b26
            · exact ok_root_3_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_3_8_11_b28
            · exact ok_root_3_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12037)
            · exact ok_root_3_8_11_b30
            · exact ok_root_3_8_11_b31

private theorem ok_root_3_8 : run_root_3 T4_8 suffix9826 = some suffix12058 := by
  have h12 : allH [] run_root_3_8 suffix12058 = some suffix12058 := rfl
  have h11 := prepend (f := run_root_3_8) ok_root_3_8_11 h12
  have h10 := prepend (f := run_root_3_8) ok_root_3_8_10 h11
  have h9 := prepend (f := run_root_3_8) ok_root_3_8_9 h10
  have h8 := prepend (f := run_root_3_8) ok_root_3_8_8 h9
  have h7 := prepend (f := run_root_3_8) ok_root_3_8_7 h8
  have h6 := prepend (f := run_root_3_8) ok_root_3_8_6 h7
  have h5 := prepend (f := run_root_3_8) ok_root_3_8_5 h6
  have h4 := prepend (f := run_root_3_8) ok_root_3_8_4 h5
  have h3 := prepend (f := run_root_3_8) ok_root_3_8_3 h4
  have h2 := prepend (f := run_root_3_8) ok_root_3_8_2 h3
  have h1 := prepend (f := run_root_3_8) ok_root_3_8_1 h2
  have h0 := prepend (f := run_root_3_8) ok_root_3_8_0 h1
  exact h0

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12058 = some suffix12071 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12071 = some suffix12071 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12071 = some suffix12071 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix9142 = some suffix12071 := by
  have h12 : allH [] run_root_3 suffix12071 = some suffix12071 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12071 = some suffix12083 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12083 = some suffix12085 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12085 = some suffix12098 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12098 = some suffix12135 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12135 = some suffix12150 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12150 = some suffix12157 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12157 = some suffix12168 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12168 = some suffix12181 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_7.v) T1_10 T2_7 L3 L4 L5 suffix0 = some suffix12181 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_7 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_10_7 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_10 T2_7 L3 L4 L5 hs_10_7 = true := by
  rw [Replay10_07.original]
  exact Replay10_07.checked
#print axioms sub2_10_7
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_10_7 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
