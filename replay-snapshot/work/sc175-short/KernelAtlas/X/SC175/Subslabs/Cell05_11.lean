import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_11.v).add v.v) T1_5 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix83 = some suffix128 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add v.v) T1_5 T2_11 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix128 = some suffix128 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix128 = some suffix157 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_11 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix157 = some suffix157 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix157 = some suffix164 := by decide +kernel

private theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.l suffix165 = some suffix166 := by decide +kernel

private theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.r suffix166 = some suffix205 := by decide +kernel

private theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.l suffix205 = some suffix209 := by decide +kernel

private theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.r suffix209 = some suffix264 := by decide +kernel

private theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.l suffix264 = some suffix265 := by decide +kernel

private theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.r suffix265 = some suffix276 := by decide +kernel

private theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.l suffix276 = some suffix277 := by decide +kernel

private theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.r suffix277 = some suffix345 := by decide +kernel

private theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.l suffix345 = some suffix440 := by decide +kernel

private theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.r suffix440 = some suffix619 := by decide +kernel

private theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.l suffix619 = some suffix630 := by decide +kernel

private theorem ok_root_8_7_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix631 = some suffix647 := by decide +kernel

private theorem ok_root_8_7_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix647 = some suffix648 := by decide +kernel

private theorem ok_root_8_7_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix648 = some suffix649 := by decide +kernel

private theorem ok_root_8_7_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix649 = some suffix650 := by decide +kernel

private theorem ok_root_8_7_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix650 = some suffix683 := by decide +kernel

private theorem ok_root_8_7_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix683 = some suffix716 := by decide +kernel

private theorem ok_root_8_7_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix716 = some suffix739 := by decide +kernel

private theorem ok_root_8_7_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix739 = some suffix770 := by decide +kernel

private theorem ok_root_8_7_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix770 = some suffix771 := by decide +kernel

private theorem ok_root_8_7_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix771 = some suffix772 := by decide +kernel

private theorem ok_root_8_7_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix772 = some suffix773 := by decide +kernel

private theorem ok_root_8_7_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix773 = some suffix774 := by decide +kernel

private theorem ok_root_8_7_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix774 = some suffix806 := by decide +kernel

private theorem ok_root_8_7_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix806 = some suffix839 := by decide +kernel

private theorem ok_root_8_7_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix839 = some suffix857 := by decide +kernel

private theorem ok_root_8_7_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix857 = some suffix890 := by decide +kernel

private theorem ok_root_8_7_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_8_7_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix891 = some suffix892 := by decide +kernel

private theorem ok_root_8_7_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix892 = some suffix892 := by decide +kernel

private theorem ok_root_8_7_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix892 = some suffix892 := by decide +kernel

private theorem ok_root_8_7_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_8_7_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix893 = some suffix894 := by decide +kernel

private theorem ok_root_8_7_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix894 = some suffix895 := by decide +kernel

private theorem ok_root_8_7_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix895 = some suffix896 := by decide +kernel

private theorem ok_root_8_7_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix896 = some suffix897 := by decide +kernel

private theorem ok_root_8_7_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix897 = some suffix898 := by decide +kernel

private theorem ok_root_8_7_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix898 = some suffix898 := by decide +kernel

private theorem ok_root_8_7_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix898 = some suffix899 := by decide +kernel

private theorem ok_root_8_7_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix899 = some suffix900 := by decide +kernel

private theorem ok_root_8_7_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_8_7_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_8_7_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix902 = some suffix903 := by decide +kernel

private theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.r suffix630 = some suffix903 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.r suffix631 = some suffix903
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_7_8_b11_b0
            · exact ok_root_8_7_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_7_8_b11_b2
            · exact ok_root_8_7_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_8_7_8_b11_b4
            · exact ok_root_8_7_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_7_8_b11_b6
            · exact ok_root_8_7_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_8_7_8_b11_b8
            · exact ok_root_8_7_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_8_7_8_b11_b10
            · exact ok_root_8_7_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_7_8_b11_b12
            · exact ok_root_8_7_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_8_7_8_b11_b14
            · exact ok_root_8_7_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_8_7_8_b11_b16
            · exact ok_root_8_7_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_8_7_8_b11_b18
            · exact ok_root_8_7_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_8_7_8_b11_b20
            · exact ok_root_8_7_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_8_7_8_b11_b22
            · exact ok_root_8_7_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_8_7_8_b11_b24
            · exact ok_root_8_7_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
            · exact ok_root_8_7_8_b11_b26
            · exact ok_root_8_7_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_8_7_8_b11_b28
            · exact ok_root_8_7_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_8_7_8_b11_b30
            · exact ok_root_8_7_8_b11_b31

private theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_8.l suffix903 = some suffix986 := by decide +kernel

private theorem ok_root_8_7_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix987 = some suffix1004 := by decide +kernel

private theorem ok_root_8_7_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix1004 = some suffix1005 := by decide +kernel

private theorem ok_root_8_7_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix1005 = some suffix1038 := by decide +kernel

private theorem ok_root_8_7_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix1038 = some suffix1070 := by decide +kernel

private theorem ok_root_8_7_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix1070 = some suffix1071 := by decide +kernel

private theorem ok_root_8_7_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix1071 = some suffix1072 := by decide +kernel

private theorem ok_root_8_7_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix1072 = some suffix1073 := by decide +kernel

private theorem ok_root_8_7_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix1073 = some suffix1074 := by decide +kernel

private theorem ok_root_8_7_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix1074 = some suffix1094 := by decide +kernel

private theorem ok_root_8_7_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix1094 = some suffix1095 := by decide +kernel

private theorem ok_root_8_7_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix1095 = some suffix1128 := by decide +kernel

private theorem ok_root_8_7_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix1128 = some suffix1161 := by decide +kernel

private theorem ok_root_8_7_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix1161 = some suffix1162 := by decide +kernel

private theorem ok_root_8_7_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix1162 = some suffix1163 := by decide +kernel

private theorem ok_root_8_7_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix1163 = some suffix1196 := by decide +kernel

private theorem ok_root_8_7_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix1196 = some suffix1228 := by decide +kernel

private theorem ok_root_8_7_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix1228 = some suffix1229 := by decide +kernel

private theorem ok_root_8_7_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix1229 = some suffix1230 := by decide +kernel

private theorem ok_root_8_7_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix1230 = some suffix1231 := by decide +kernel

private theorem ok_root_8_7_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix1231 = some suffix1232 := by decide +kernel

private theorem ok_root_8_7_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix1232 = some suffix1232 := by decide +kernel

private theorem ok_root_8_7_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix1232 = some suffix1232 := by decide +kernel

private theorem ok_root_8_7_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_8_7_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_8_7_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix1234 = some suffix1235 := by decide +kernel

private theorem ok_root_8_7_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix1235 = some suffix1236 := by decide +kernel

private theorem ok_root_8_7_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix1236 = some suffix1237 := by decide +kernel

private theorem ok_root_8_7_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix1237 = some suffix1260 := by decide +kernel

private theorem ok_root_8_7_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix1260 = some suffix1261 := by decide +kernel

private theorem ok_root_8_7_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix1261 = some suffix1262 := by decide +kernel

private theorem ok_root_8_7_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.l suffix1262 = some suffix1281 := by decide +kernel

private theorem ok_root_8_7_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.l.r T5_8.r.r suffix1281 = some suffix1298 := by decide +kernel

private theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_8.r suffix986 = some suffix1298 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_7.l T5_8.r suffix987 = some suffix1298
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1228)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
            · exact ok_root_8_7_8_b13_b0
            · exact ok_root_8_7_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_8_7_8_b13_b2
            · exact ok_root_8_7_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_8_7_8_b13_b4
            · exact ok_root_8_7_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1073)
            · exact ok_root_8_7_8_b13_b6
            · exact ok_root_8_7_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_8_7_8_b13_b8
            · exact ok_root_8_7_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_8_7_8_b13_b10
            · exact ok_root_8_7_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1162)
            · exact ok_root_8_7_8_b13_b12
            · exact ok_root_8_7_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_8_7_8_b13_b14
            · exact ok_root_8_7_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
            · exact ok_root_8_7_8_b13_b16
            · exact ok_root_8_7_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1231)
            · exact ok_root_8_7_8_b13_b18
            · exact ok_root_8_7_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
            · exact ok_root_8_7_8_b13_b20
            · exact ok_root_8_7_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_8_7_8_b13_b22
            · exact ok_root_8_7_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
            · exact ok_root_8_7_8_b13_b24
            · exact ok_root_8_7_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_8_7_8_b13_b26
            · exact ok_root_8_7_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
            · exact ok_root_8_7_8_b13_b28
            · exact ok_root_8_7_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
            · exact ok_root_8_7_8_b13_b30
            · exact ok_root_8_7_8_b13_b31

private theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_8.l suffix1298 = some suffix1386 := by decide +kernel

private theorem ok_root_8_7_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix1387 = some suffix1420 := by decide +kernel

private theorem ok_root_8_7_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix1420 = some suffix1453 := by decide +kernel

private theorem ok_root_8_7_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix1453 = some suffix1485 := by decide +kernel

private theorem ok_root_8_7_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix1485 = some suffix1518 := by decide +kernel

private theorem ok_root_8_7_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1518 = some suffix1551 := by decide +kernel

private theorem ok_root_8_7_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix1551 = some suffix1584 := by decide +kernel

private theorem ok_root_8_7_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix1584 = some suffix1585 := by decide +kernel

private theorem ok_root_8_7_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix1585 = some suffix1618 := by decide +kernel

private theorem ok_root_8_7_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix1618 = some suffix1651 := by decide +kernel

private theorem ok_root_8_7_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix1651 = some suffix1684 := by decide +kernel

private theorem ok_root_8_7_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix1684 = some suffix1717 := by decide +kernel

private theorem ok_root_8_7_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix1717 = some suffix1750 := by decide +kernel

private theorem ok_root_8_7_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix1750 = some suffix1783 := by decide +kernel

private theorem ok_root_8_7_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix1783 = some suffix1816 := by decide +kernel

private theorem ok_root_8_7_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix1816 = some suffix1849 := by decide +kernel

private theorem ok_root_8_7_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix1849 = some suffix1882 := by decide +kernel

private theorem ok_root_8_7_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.l suffix1882 = some suffix1883 := by decide +kernel

private theorem ok_root_8_7_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_8.r.r suffix1883 = some suffix1884 := by decide +kernel

private theorem ok_root_8_7_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.l suffix1884 = some suffix1885 := by decide +kernel

private theorem ok_root_8_7_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_8.r.r suffix1885 = some suffix1886 := by decide +kernel

private theorem ok_root_8_7_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1886 = some suffix1887 := by decide +kernel

private theorem ok_root_8_7_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_8.r.r suffix1887 = some suffix1888 := by decide +kernel

private theorem ok_root_8_7_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.l suffix1888 = some suffix1889 := by decide +kernel

private theorem ok_root_8_7_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_8.r.r suffix1889 = some suffix1890 := by decide +kernel

private theorem ok_root_8_7_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.l suffix1890 = some suffix1923 := by decide +kernel

private theorem ok_root_8_7_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_8.r.r suffix1923 = some suffix1956 := by decide +kernel

private theorem ok_root_8_7_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.l suffix1956 = some suffix1957 := by decide +kernel

private theorem ok_root_8_7_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_8.r.r suffix1957 = some suffix1990 := by decide +kernel

private theorem ok_root_8_7_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.l suffix1990 = some suffix2021 := by decide +kernel

private theorem ok_root_8_7_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_8.r.r suffix2021 = some suffix2054 := by decide +kernel

private theorem ok_root_8_7_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.l suffix2054 = some suffix2085 := by decide +kernel

private theorem ok_root_8_7_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_8.r.r suffix2085 = some suffix2118 := by decide +kernel

private theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_8.r suffix1386 = some suffix2118 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_7.r T5_8.r suffix1387 = some suffix2118
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_8_7_8_b15_b0
            · exact ok_root_8_7_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
            · exact ok_root_8_7_8_b15_b2
            · exact ok_root_8_7_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
            · exact ok_root_8_7_8_b15_b4
            · exact ok_root_8_7_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
            · exact ok_root_8_7_8_b15_b6
            · exact ok_root_8_7_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1651)
            · exact ok_root_8_7_8_b15_b8
            · exact ok_root_8_7_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
            · exact ok_root_8_7_8_b15_b10
            · exact ok_root_8_7_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
            · exact ok_root_8_7_8_b15_b12
            · exact ok_root_8_7_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_8_7_8_b15_b14
            · exact ok_root_8_7_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
            · exact ok_root_8_7_8_b15_b16
            · exact ok_root_8_7_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_8_7_8_b15_b18
            · exact ok_root_8_7_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_8_7_8_b15_b20
            · exact ok_root_8_7_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1889)
            · exact ok_root_8_7_8_b15_b22
            · exact ok_root_8_7_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_8_7_8_b15_b24
            · exact ok_root_8_7_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1957)
            · exact ok_root_8_7_8_b15_b26
            · exact ok_root_8_7_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_8_7_8_b15_b28
            · exact ok_root_8_7_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
            · exact ok_root_8_7_8_b15_b30
            · exact ok_root_8_7_8_b15_b31

private theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_8.l suffix2118 = some suffix2119 := by decide +kernel

private theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_8.r suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_8.l suffix2120 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_8.r suffix2120 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_8.l suffix2120 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_8.r suffix2120 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_8.l suffix2120 = some suffix2120 := by decide +kernel

private theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_8.r suffix2120 = some suffix2121 := by decide +kernel

private theorem ok_root_8_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_8.l suffix2121 = some suffix2122 := by decide +kernel

private theorem ok_root_8_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_8.r suffix2122 = some suffix2123 := by decide +kernel

private theorem ok_root_8_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_8.l suffix2123 = some suffix2124 := by decide +kernel

private theorem ok_root_8_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_8.r suffix2124 = some suffix2125 := by decide +kernel

private theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_8.l suffix2125 = some suffix2126 := by decide +kernel

private theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_8.r suffix2126 = some suffix2127 := by decide +kernel

private theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.l suffix2127 = some suffix2128 := by decide +kernel

private theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_8.r suffix2128 = some suffix2129 := by decide +kernel

private theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_5 T2_11 T3_8 T4_7 T5_8 suffix164 = some suffix2129 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_7 T5_8 suffix165 = some suffix2129
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix209)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix277)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2122)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2124)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2128)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

private theorem ok_root_8_7_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.l suffix2130 = some suffix2133 := by decide +kernel

private theorem ok_root_8_7_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_9.r suffix2133 = some suffix2133 := by decide +kernel

private theorem ok_root_8_7_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.l suffix2133 = some suffix2164 := by decide +kernel

private theorem ok_root_8_7_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_9.r suffix2164 = some suffix2165 := by decide +kernel

private theorem ok_root_8_7_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.l suffix2165 = some suffix2167 := by decide +kernel

private theorem ok_root_8_7_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_9.r suffix2167 = some suffix2167 := by decide +kernel

private theorem ok_root_8_7_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.l suffix2167 = some suffix2204 := by decide +kernel

private theorem ok_root_8_7_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_9.r suffix2204 = some suffix2205 := by decide +kernel

private theorem ok_root_8_7_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.l suffix2205 = some suffix2227 := by decide +kernel

private theorem ok_root_8_7_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_9.r suffix2227 = some suffix2227 := by decide +kernel

private theorem ok_root_8_7_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.l suffix2227 = some suffix2334 := by decide +kernel

private theorem ok_root_8_7_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_9.r suffix2334 = some suffix2335 := by decide +kernel

private theorem ok_root_8_7_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.l suffix2335 = some suffix2348 := by decide +kernel

private theorem ok_root_8_7_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_9.r suffix2348 = some suffix2348 := by decide +kernel

private theorem ok_root_8_7_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix2349 = some suffix2382 := by decide +kernel

private theorem ok_root_8_7_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix2382 = some suffix2383 := by decide +kernel

private theorem ok_root_8_7_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix2383 = some suffix2416 := by decide +kernel

private theorem ok_root_8_7_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix2416 = some suffix2417 := by decide +kernel

private theorem ok_root_8_7_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix2417 = some suffix2446 := by decide +kernel

private theorem ok_root_8_7_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix2446 = some suffix2447 := by decide +kernel

private theorem ok_root_8_7_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix2447 = some suffix2480 := by decide +kernel

private theorem ok_root_8_7_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix2480 = some suffix2481 := by decide +kernel

private theorem ok_root_8_7_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix2481 = some suffix2514 := by decide +kernel

private theorem ok_root_8_7_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix2514 = some suffix2515 := by decide +kernel

private theorem ok_root_8_7_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix2515 = some suffix2548 := by decide +kernel

private theorem ok_root_8_7_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix2548 = some suffix2549 := by decide +kernel

private theorem ok_root_8_7_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix2549 = some suffix2582 := by decide +kernel

private theorem ok_root_8_7_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2582 = some suffix2583 := by decide +kernel

private theorem ok_root_8_7_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2583 = some suffix2616 := by decide +kernel

private theorem ok_root_8_7_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2616 = some suffix2649 := by decide +kernel

private theorem ok_root_8_7_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.l suffix2649 = some suffix2650 := by decide +kernel

private theorem ok_root_8_7_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.l T5_9.l.r suffix2650 = some suffix2651 := by decide +kernel

private theorem ok_root_8_7_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.l suffix2651 = some suffix2652 := by decide +kernel

private theorem ok_root_8_7_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_7.r.r T5_9.l.r suffix2652 = some suffix2653 := by decide +kernel

private theorem ok_root_8_7_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.l suffix2653 = some suffix2654 := by decide +kernel

private theorem ok_root_8_7_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.l T5_9.l.r suffix2654 = some suffix2654 := by decide +kernel

private theorem ok_root_8_7_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.l suffix2654 = some suffix2655 := by decide +kernel

private theorem ok_root_8_7_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_7.r.r T5_9.l.r suffix2655 = some suffix2656 := by decide +kernel

private theorem ok_root_8_7_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.l suffix2656 = some suffix2657 := by decide +kernel

private theorem ok_root_8_7_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.l T5_9.l.r suffix2657 = some suffix2658 := by decide +kernel

private theorem ok_root_8_7_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.l suffix2658 = some suffix2659 := by decide +kernel

private theorem ok_root_8_7_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_7.r.r T5_9.l.r suffix2659 = some suffix2660 := by decide +kernel

private theorem ok_root_8_7_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.l suffix2660 = some suffix2661 := by decide +kernel

private theorem ok_root_8_7_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.l T5_9.l.r suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_8_7_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.l suffix2662 = some suffix2695 := by decide +kernel

private theorem ok_root_8_7_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_7.r.r T5_9.l.r suffix2695 = some suffix2696 := by decide +kernel

private theorem ok_root_8_7_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.l suffix2348 = some suffix2696 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.l suffix2349 = some suffix2696
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2649)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_8_7_9_b14_b0
            · exact ok_root_8_7_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
            · exact ok_root_8_7_9_b14_b2
            · exact ok_root_8_7_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2446)
            · exact ok_root_8_7_9_b14_b4
            · exact ok_root_8_7_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_8_7_9_b14_b6
            · exact ok_root_8_7_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
            · exact ok_root_8_7_9_b14_b8
            · exact ok_root_8_7_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2548)
            · exact ok_root_8_7_9_b14_b10
            · exact ok_root_8_7_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_8_7_9_b14_b12
            · exact ok_root_8_7_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_7_9_b14_b14
            · exact ok_root_8_7_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2650)
            · exact ok_root_8_7_9_b14_b16
            · exact ok_root_8_7_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
            · exact ok_root_8_7_9_b14_b18
            · exact ok_root_8_7_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
            · exact ok_root_8_7_9_b14_b20
            · exact ok_root_8_7_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2655)
            · exact ok_root_8_7_9_b14_b22
            · exact ok_root_8_7_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2657)
            · exact ok_root_8_7_9_b14_b24
            · exact ok_root_8_7_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2659)
            · exact ok_root_8_7_9_b14_b26
            · exact ok_root_8_7_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_7_9_b14_b28
            · exact ok_root_8_7_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2695)
            · exact ok_root_8_7_9_b14_b30
            · exact ok_root_8_7_9_b14_b31

private theorem ok_root_8_7_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_7.r T5_9.r suffix2696 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.l suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.l T5_9.r suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.l suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_7.r T5_9.r suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.l suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.l T5_9.r suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.l suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_7.r T5_9.r suffix2697 = some suffix2697 := by decide +kernel

private theorem ok_root_8_7_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.l suffix2697 = some suffix2698 := by decide +kernel

private theorem ok_root_8_7_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.l T5_9.r suffix2698 = some suffix2698 := by decide +kernel

private theorem ok_root_8_7_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.l suffix2698 = some suffix2699 := by decide +kernel

private theorem ok_root_8_7_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_7.r T5_9.r suffix2699 = some suffix2699 := by decide +kernel

private theorem ok_root_8_7_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.l suffix2699 = some suffix2700 := by decide +kernel

private theorem ok_root_8_7_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.l T5_9.r suffix2700 = some suffix2700 := by decide +kernel

private theorem ok_root_8_7_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.l suffix2700 = some suffix2701 := by decide +kernel

private theorem ok_root_8_7_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_7.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_7.r T5_9.r suffix2701 = some suffix2702 := by decide +kernel

private theorem ok_root_8_7_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add T5_9.v) T1_5 T2_11 T3_8 T4_7 T5_9 suffix2129 = some suffix2702 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_7 T5_9 suffix2130 = some suffix2702
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2133)
            · exact ok_root_8_7_9_b0
            · exact ok_root_8_7_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_8_7_9_b2
            · exact ok_root_8_7_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2167)
            · exact ok_root_8_7_9_b4
            · exact ok_root_8_7_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_8_7_9_b6
            · exact ok_root_8_7_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_8_7_9_b8
            · exact ok_root_8_7_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
            · exact ok_root_8_7_9_b10
            · exact ok_root_8_7_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_8_7_9_b12
            · exact ok_root_8_7_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2696)
            · exact ok_root_8_7_9_b14
            · exact ok_root_8_7_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b16
            · exact ok_root_8_7_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b18
            · exact ok_root_8_7_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b20
            · exact ok_root_8_7_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
            · exact ok_root_8_7_9_b22
            · exact ok_root_8_7_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2698)
            · exact ok_root_8_7_9_b24
            · exact ok_root_8_7_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
            · exact ok_root_8_7_9_b26
            · exact ok_root_8_7_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2700)
            · exact ok_root_8_7_9_b28
            · exact ok_root_8_7_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2701)
            · exact ok_root_8_7_9_b30
            · exact ok_root_8_7_9_b31

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2702 = some suffix2703 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2703 = some suffix2703 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix157 = some suffix2703 := by
  have h12 : allH [] run_root_8_7 suffix2703 = some suffix2703 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_11 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix2703 = some suffix2704 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix2704 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix2705 = some suffix2705 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix2705 = some suffix2706 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix2706 = some suffix2914 := by decide +kernel

private theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.l suffix2915 = some suffix2918 := by decide +kernel

private theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.l T5_9.r suffix2918 = some suffix2919 := by decide +kernel

private theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.l suffix2919 = some suffix2919 := by decide +kernel

private theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.l T4_8.r T5_9.r suffix2919 = some suffix2919 := by decide +kernel

private theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.l suffix2919 = some suffix2929 := by decide +kernel

private theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.l T5_9.r suffix2929 = some suffix2930 := by decide +kernel

private theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.l suffix2930 = some suffix2931 := by decide +kernel

private theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_8.r T4_8.r T5_9.r suffix2931 = some suffix2932 := by decide +kernel

private theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.l suffix2932 = some suffix2943 := by decide +kernel

private theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.l T5_9.r suffix2943 = some suffix2944 := by decide +kernel

private theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.l suffix2944 = some suffix2945 := by decide +kernel

private theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.l T4_8.r T5_9.r suffix2945 = some suffix2945 := by decide +kernel

private theorem ok_root_8_8_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix2946 = some suffix2978 := by decide +kernel

private theorem ok_root_8_8_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix2978 = some suffix2979 := by decide +kernel

private theorem ok_root_8_8_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_8_8_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_8_8_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix2981 = some suffix3014 := by decide +kernel

private theorem ok_root_8_8_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix3014 = some suffix3046 := by decide +kernel

private theorem ok_root_8_8_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix3046 = some suffix3075 := by decide +kernel

private theorem ok_root_8_8_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix3075 = some suffix3100 := by decide +kernel

private theorem ok_root_8_8_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix3100 = some suffix3133 := by decide +kernel

private theorem ok_root_8_8_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix3133 = some suffix3134 := by decide +kernel

private theorem ok_root_8_8_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix3134 = some suffix3135 := by decide +kernel

private theorem ok_root_8_8_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix3135 = some suffix3136 := by decide +kernel

private theorem ok_root_8_8_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix3136 = some suffix3169 := by decide +kernel

private theorem ok_root_8_8_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix3169 = some suffix3202 := by decide +kernel

private theorem ok_root_8_8_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix3202 = some suffix3235 := by decide +kernel

private theorem ok_root_8_8_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix3235 = some suffix3268 := by decide +kernel

private theorem ok_root_8_8_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.l suffix3268 = some suffix3269 := by decide +kernel

private theorem ok_root_8_8_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.l T5_9.l.r suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_8_8_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.l suffix3270 = some suffix3271 := by decide +kernel

private theorem ok_root_8_8_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.l T4_8.l.r T5_9.l.r suffix3271 = some suffix3272 := by decide +kernel

private theorem ok_root_8_8_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.l suffix3272 = some suffix3273 := by decide +kernel

private theorem ok_root_8_8_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.l T5_9.l.r suffix3273 = some suffix3274 := by decide +kernel

private theorem ok_root_8_8_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.l suffix3274 = some suffix3275 := by decide +kernel

private theorem ok_root_8_8_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_8.r.r T4_8.l.r T5_9.l.r suffix3275 = some suffix3276 := by decide +kernel

private theorem ok_root_8_8_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.l suffix3276 = some suffix3277 := by decide +kernel

private theorem ok_root_8_8_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.l T5_9.l.r suffix3277 = some suffix3278 := by decide +kernel

private theorem ok_root_8_8_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.l suffix3278 = some suffix3279 := by decide +kernel

private theorem ok_root_8_8_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.l T4_8.l.r T5_9.l.r suffix3279 = some suffix3280 := by decide +kernel

private theorem ok_root_8_8_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.l suffix3280 = some suffix3281 := by decide +kernel

private theorem ok_root_8_8_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.l T5_9.l.r suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_8_8_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.l suffix3282 = some suffix3283 := by decide +kernel

private theorem ok_root_8_8_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_8.r.r T4_8.l.r T5_9.l.r suffix3283 = some suffix3284 := by decide +kernel

private theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.l suffix2945 = some suffix3284 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.l suffix2946 = some suffix3284
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_8_8_9_b12_b0
            · exact ok_root_8_8_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_8_8_9_b12_b2
            · exact ok_root_8_8_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_8_8_9_b12_b4
            · exact ok_root_8_8_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3075)
            · exact ok_root_8_8_9_b12_b6
            · exact ok_root_8_8_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_8_8_9_b12_b8
            · exact ok_root_8_8_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_8_8_9_b12_b10
            · exact ok_root_8_8_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_8_8_9_b12_b12
            · exact ok_root_8_8_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_8_8_9_b12_b14
            · exact ok_root_8_8_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_8_8_9_b12_b16
            · exact ok_root_8_8_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_8_8_9_b12_b18
            · exact ok_root_8_8_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_8_8_9_b12_b20
            · exact ok_root_8_8_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
            · exact ok_root_8_8_9_b12_b22
            · exact ok_root_8_8_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
            · exact ok_root_8_8_9_b12_b24
            · exact ok_root_8_8_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3279)
            · exact ok_root_8_8_9_b12_b26
            · exact ok_root_8_8_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_8_8_9_b12_b28
            · exact ok_root_8_8_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3283)
            · exact ok_root_8_8_9_b12_b30
            · exact ok_root_8_8_9_b12_b31

private theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.l T5_9.r suffix3284 = some suffix3299 := by decide +kernel

private theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.l suffix3299 = some suffix3309 := by decide +kernel

private theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_8.r T4_8.r T5_9.r suffix3309 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.l suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.l T5_9.r suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.l suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.l T4_8.r T5_9.r suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.l suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.l T5_9.r suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.l suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_8.r T4_8.r T5_9.r suffix3310 = some suffix3310 := by decide +kernel

private theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.l suffix3310 = some suffix3311 := by decide +kernel

private theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.l T5_9.r suffix3311 = some suffix3311 := by decide +kernel

private theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.l suffix3311 = some suffix3311 := by decide +kernel

private theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.l T4_8.r T5_9.r suffix3311 = some suffix3311 := by decide +kernel

private theorem ok_root_8_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.l suffix3311 = some suffix3312 := by decide +kernel

private theorem ok_root_8_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.l T5_9.r suffix3312 = some suffix3313 := by decide +kernel

private theorem ok_root_8_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.l suffix3313 = some suffix3313 := by decide +kernel

private theorem ok_root_8_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_8.r T4_8.r T5_9.r suffix3313 = some suffix3313 := by decide +kernel

private theorem ok_root_8_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_8.v).add T5_9.v) T1_5 T2_11 T3_8 T4_8 T5_9 suffix2914 = some suffix3313 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_8 T4_8 T5_9 suffix2915 = some suffix3313
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
            · exact ok_root_8_8_9_b0
            · exact ok_root_8_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_8_8_9_b2
            · exact ok_root_8_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2929)
            · exact ok_root_8_8_9_b4
            · exact ok_root_8_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_8_9_b6
            · exact ok_root_8_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_8_9_b8
            · exact ok_root_8_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_8_8_9_b10
            · exact ok_root_8_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3284)
            · exact ok_root_8_8_9_b12
            · exact ok_root_8_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
            · exact ok_root_8_8_9_b14
            · exact ok_root_8_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b16
            · exact ok_root_8_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b18
            · exact ok_root_8_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b20
            · exact ok_root_8_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_8_8_9_b22
            · exact ok_root_8_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
            · exact ok_root_8_8_9_b24
            · exact ok_root_8_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
            · exact ok_root_8_8_9_b26
            · exact ok_root_8_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
            · exact ok_root_8_8_9_b28
            · exact ok_root_8_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
            · exact ok_root_8_8_9_b30
            · exact ok_root_8_8_9_b31

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix3313 = some suffix3316 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix3316 = some suffix3317 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2703 = some suffix3317 := by
  have h12 : allH [] run_root_8_8 suffix3317 = some suffix3317 := rfl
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

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3317 = some suffix3319 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3319 = some suffix3319 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3319 = some suffix3319 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix128 = some suffix3319 := by
  have h12 : allH [] run_root_8 suffix3319 = some suffix3319 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add v.v) T1_5 T2_11 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3319 = some suffix3319 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3319 = some suffix3319 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3319 = some suffix3321 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3321 = some suffix3321 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix3321 = some suffix3321 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix3321 = some suffix3321 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix3321 = some suffix3323 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_11 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_4 : run_root_9_7 T5_4 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_5 : run_root_9_7 T5_5 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix3323 = some suffix3323 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix3323 = some suffix3325 := by decide +kernel

private theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix3325 = some suffix3509 := by decide +kernel

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix3509 = some suffix3627 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix3323 = some suffix3627 := by
  have h12 : allH [] run_root_9_7 suffix3627 = some suffix3627 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_11 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_4 : run_root_9_8 T5_4 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_5 : run_root_9_8 T5_5 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix3627 = some suffix3627 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix3627 = some suffix3628 := by decide +kernel

private theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix3628 = some suffix3779 := by decide +kernel

private theorem ok_root_9_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.l suffix3780 = some suffix3785 := by decide +kernel

private theorem ok_root_9_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.l T5_9.r suffix3785 = some suffix3786 := by decide +kernel

private theorem ok_root_9_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.l suffix3786 = some suffix3787 := by decide +kernel

private theorem ok_root_9_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.l T4_8.r T5_9.r suffix3787 = some suffix3788 := by decide +kernel

private theorem ok_root_9_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.l suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_9_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.l T5_9.r suffix3788 = some suffix3788 := by decide +kernel

private theorem ok_root_9_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.l suffix3788 = some suffix3789 := by decide +kernel

private theorem ok_root_9_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.l T3_9.r T4_8.r T5_9.r suffix3789 = some suffix3789 := by decide +kernel

private theorem ok_root_9_8_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix3790 = some suffix3823 := by decide +kernel

private theorem ok_root_9_8_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix3823 = some suffix3824 := by decide +kernel

private theorem ok_root_9_8_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix3824 = some suffix3853 := by decide +kernel

private theorem ok_root_9_8_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix3853 = some suffix3854 := by decide +kernel

private theorem ok_root_9_8_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix3854 = some suffix3855 := by decide +kernel

private theorem ok_root_9_8_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix3855 = some suffix3856 := by decide +kernel

private theorem ok_root_9_8_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix3856 = some suffix3857 := by decide +kernel

private theorem ok_root_9_8_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix3857 = some suffix3858 := by decide +kernel

private theorem ok_root_9_8_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix3858 = some suffix3891 := by decide +kernel

private theorem ok_root_9_8_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix3891 = some suffix3924 := by decide +kernel

private theorem ok_root_9_8_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix3924 = some suffix3957 := by decide +kernel

private theorem ok_root_9_8_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix3957 = some suffix3990 := by decide +kernel

private theorem ok_root_9_8_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix3990 = some suffix4023 := by decide +kernel

private theorem ok_root_9_8_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix4023 = some suffix4054 := by decide +kernel

private theorem ok_root_9_8_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix4054 = some suffix4087 := by decide +kernel

private theorem ok_root_9_8_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.l T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix4087 = some suffix4120 := by decide +kernel

private theorem ok_root_9_8_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.l suffix4120 = some suffix4121 := by decide +kernel

private theorem ok_root_9_8_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.l T5_9.l.r suffix4121 = some suffix4122 := by decide +kernel

private theorem ok_root_9_8_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.l suffix4122 = some suffix4123 := by decide +kernel

private theorem ok_root_9_8_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.l T4_8.l.r T5_9.l.r suffix4123 = some suffix4124 := by decide +kernel

private theorem ok_root_9_8_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.l suffix4124 = some suffix4125 := by decide +kernel

private theorem ok_root_9_8_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.l T5_9.l.r suffix4125 = some suffix4125 := by decide +kernel

private theorem ok_root_9_8_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.l suffix4125 = some suffix4126 := by decide +kernel

private theorem ok_root_9_8_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.l T3_9.l.r T4_8.l.r T5_9.l.r suffix4126 = some suffix4127 := by decide +kernel

private theorem ok_root_9_8_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.l suffix4127 = some suffix4128 := by decide +kernel

private theorem ok_root_9_8_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.l T5_9.l.r suffix4128 = some suffix4129 := by decide +kernel

private theorem ok_root_9_8_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.l suffix4129 = some suffix4130 := by decide +kernel

private theorem ok_root_9_8_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.l T4_8.l.r T5_9.l.r suffix4130 = some suffix4131 := by decide +kernel

private theorem ok_root_9_8_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.l suffix4131 = some suffix4132 := by decide +kernel

private theorem ok_root_9_8_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.l T5_9.l.r suffix4132 = some suffix4133 := by decide +kernel

private theorem ok_root_9_8_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.l suffix4133 = some suffix4134 := by decide +kernel

private theorem ok_root_9_8_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_5.l.r T2_11.r.r T3_9.l.r T4_8.l.r T5_9.l.r suffix4134 = some suffix4135 := by decide +kernel

private theorem ok_root_9_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.l suffix3789 = some suffix4135 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.l suffix3790 = some suffix4135
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
            · exact ok_root_9_8_9_b8_b0
            · exact ok_root_9_8_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
            · exact ok_root_9_8_9_b8_b2
            · exact ok_root_9_8_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3855)
            · exact ok_root_9_8_9_b8_b4
            · exact ok_root_9_8_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_9_8_9_b8_b6
            · exact ok_root_9_8_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_9_8_9_b8_b8
            · exact ok_root_9_8_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3957)
            · exact ok_root_9_8_9_b8_b10
            · exact ok_root_9_8_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4023)
            · exact ok_root_9_8_9_b8_b12
            · exact ok_root_9_8_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
            · exact ok_root_9_8_9_b8_b14
            · exact ok_root_9_8_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4121)
            · exact ok_root_9_8_9_b8_b16
            · exact ok_root_9_8_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_9_8_9_b8_b18
            · exact ok_root_9_8_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_9_8_9_b8_b20
            · exact ok_root_9_8_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_9_8_9_b8_b22
            · exact ok_root_9_8_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_9_8_9_b8_b24
            · exact ok_root_9_8_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
            · exact ok_root_9_8_9_b8_b26
            · exact ok_root_9_8_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4132)
            · exact ok_root_9_8_9_b8_b28
            · exact ok_root_9_8_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4134)
            · exact ok_root_9_8_9_b8_b30
            · exact ok_root_9_8_9_b8_b31

private theorem ok_root_9_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.l T5_9.r suffix4135 = some suffix4151 := by decide +kernel

private theorem ok_root_9_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.l suffix4151 = some suffix4266 := by decide +kernel

private theorem ok_root_9_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.l T4_8.r T5_9.r suffix4266 = some suffix4283 := by decide +kernel

private theorem ok_root_9_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.l suffix4283 = some suffix4296 := by decide +kernel

private theorem ok_root_9_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.l T5_9.r suffix4296 = some suffix4299 := by decide +kernel

private theorem ok_root_9_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.l suffix4299 = some suffix4312 := by decide +kernel

private theorem ok_root_9_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.l T2_11.r T3_9.r T4_8.r T5_9.r suffix4312 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.l suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.l T5_9.r suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.l suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.l T4_8.r T5_9.r suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.r T4_8.l T5_9.l suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.r T4_8.l T5_9.r suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.l T3_9.r T4_8.r T5_9.l suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.l.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.l T3_9.r T4_8.r T5_9.r suffix4320 = some suffix4320 := by decide +kernel

private theorem ok_root_9_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_9.l T4_8.l T5_9.l suffix4320 = some suffix4321 := by decide +kernel

private theorem ok_root_9_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_9.l T4_8.l T5_9.r suffix4321 = some suffix4322 := by decide +kernel

private theorem ok_root_9_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_9.l T4_8.r T5_9.l suffix4322 = some suffix4323 := by decide +kernel

private theorem ok_root_9_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.l.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_9.l T4_8.r T5_9.r suffix4323 = some suffix4324 := by decide +kernel

private theorem ok_root_9_8_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.l.v) T1_5.r T2_11.r T3_9.r T4_8.l T5_9.l suffix4324 = some suffix4325 := by decide +kernel

private theorem ok_root_9_8_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.l.v).add T5_9.r.v) T1_5.r T2_11.r T3_9.r T4_8.l T5_9.r suffix4325 = some suffix4325 := by decide +kernel

private theorem ok_root_9_8_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.l.v) T1_5.r T2_11.r T3_9.r T4_8.r T5_9.l suffix4325 = some suffix4326 := by decide +kernel

private theorem ok_root_9_8_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_11.r.v).add T3_9.r.v).add T4_8.r.v).add T5_9.r.v) T1_5.r T2_11.r T3_9.r T4_8.r T5_9.r suffix4326 = some suffix4327 := by decide +kernel

private theorem ok_root_9_8_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_9.v).add T4_8.v).add T5_9.v) T1_5 T2_11 T3_9 T4_8 T5_9 suffix3779 = some suffix4327 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_11 T3_9 T4_8 T5_9 suffix3780 = some suffix4327
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
            · exact ok_root_9_8_9_b0
            · exact ok_root_9_8_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_9_8_9_b2
            · exact ok_root_9_8_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_9_8_9_b4
            · exact ok_root_9_8_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
            · exact ok_root_9_8_9_b6
            · exact ok_root_9_8_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4135)
            · exact ok_root_9_8_9_b8
            · exact ok_root_9_8_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4266)
            · exact ok_root_9_8_9_b10
            · exact ok_root_9_8_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4296)
            · exact ok_root_9_8_9_b12
            · exact ok_root_9_8_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
            · exact ok_root_9_8_9_b14
            · exact ok_root_9_8_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
            · exact ok_root_9_8_9_b16
            · exact ok_root_9_8_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
            · exact ok_root_9_8_9_b18
            · exact ok_root_9_8_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
            · exact ok_root_9_8_9_b20
            · exact ok_root_9_8_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
            · exact ok_root_9_8_9_b22
            · exact ok_root_9_8_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_9_8_9_b24
            · exact ok_root_9_8_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4323)
            · exact ok_root_9_8_9_b26
            · exact ok_root_9_8_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
            · exact ok_root_9_8_9_b28
            · exact ok_root_9_8_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_9_8_9_b30
            · exact ok_root_9_8_9_b31

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix4327 = some suffix4331 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix4331 = some suffix4331 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix3627 = some suffix4331 := by
  have h12 : allH [] run_root_9_8 suffix4331 = some suffix4331 := rfl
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

private theorem ok_root_9_9 : run_root_9 T4_9 suffix4331 = some suffix4341 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix4341 = some suffix4343 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix4343 = some suffix4343 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3319 = some suffix4343 := by
  have h12 : allH [] run_root_9 suffix4343 = some suffix4343 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix4343 = some suffix4364 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4364 = some suffix4375 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_11.v) T1_5 T2_11 L3 L4 L5 suffix0 = some suffix4375 := by
  have h12 : allH [] run_root suffix4375 = some suffix4375 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_11 L3 L4 L5 hs_5_11 = true := by
  rw [Replay05_11.original]
  exact Replay05_11.checked
#print axioms sub2_5_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
