import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell00_06
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_6.v).add v.v) T1_0 T2_6 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix10 = some suffix52 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_2.v).add v.v) T1_0 T2_6 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix52 = some suffix52 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix52 = some suffix53 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix53 = some suffix59 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix59 = some suffix70 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix70 = some suffix132 := by decide +kernel

private noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_2.v).add T4_5.v).add v.v) T1_0 T2_6 T3_2 T4_5 v

private theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix132 = some suffix132 := by decide +kernel

private theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix132 = some suffix132 := by decide +kernel

private theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix132 = some suffix132 := by decide +kernel

private theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix132 = some suffix142 := by decide +kernel

private theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.l suffix143 = some suffix152 := by decide +kernel

private theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.l T5_4.r suffix152 = some suffix153 := by decide +kernel

private theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.l suffix153 = some suffix154 := by decide +kernel

private theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.l T4_5.r T5_4.r suffix154 = some suffix155 := by decide +kernel

private theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.l suffix155 = some suffix160 := by decide +kernel

private theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.l T5_4.r suffix160 = some suffix161 := by decide +kernel

private theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.l suffix161 = some suffix162 := by decide +kernel

private theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_2.r T4_5.r T5_4.r suffix162 = some suffix163 := by decide +kernel

private theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.l suffix163 = some suffix164 := by decide +kernel

private theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.l T5_4.r suffix164 = some suffix165 := by decide +kernel

private theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.l suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.l T4_5.r T5_4.r suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.l suffix165 = some suffix165 := by decide +kernel

private theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.l T5_4.r suffix165 = some suffix166 := by decide +kernel

private theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.l suffix166 = some suffix166 := by decide +kernel

private theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_2.r T4_5.r T5_4.r suffix166 = some suffix166 := by decide +kernel

private theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.l suffix166 = some suffix369 := by decide +kernel

private theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.l T5_4.r suffix369 = some suffix540 := by decide +kernel

private theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.l suffix540 = some suffix599 := by decide +kernel

private theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.l T4_5.r T5_4.r suffix599 = some suffix691 := by decide +kernel

private theorem ok_root_2_5_4_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix692 = some suffix693 := by decide +kernel

private theorem ok_root_2_5_4_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix693 = some suffix725 := by decide +kernel

private theorem ok_root_2_5_4_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix725 = some suffix726 := by decide +kernel

private theorem ok_root_2_5_4_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix726 = some suffix758 := by decide +kernel

private theorem ok_root_2_5_4_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix758 = some suffix759 := by decide +kernel

private theorem ok_root_2_5_4_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix759 = some suffix770 := by decide +kernel

private theorem ok_root_2_5_4_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix770 = some suffix771 := by decide +kernel

private theorem ok_root_2_5_4_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix771 = some suffix789 := by decide +kernel

private theorem ok_root_2_5_4_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix789 = some suffix790 := by decide +kernel

private theorem ok_root_2_5_4_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix790 = some suffix791 := by decide +kernel

private theorem ok_root_2_5_4_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix791 = some suffix792 := by decide +kernel

private theorem ok_root_2_5_4_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix792 = some suffix793 := by decide +kernel

private theorem ok_root_2_5_4_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix793 = some suffix793 := by decide +kernel

private theorem ok_root_2_5_4_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix793 = some suffix794 := by decide +kernel

private theorem ok_root_2_5_4_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix794 = some suffix794 := by decide +kernel

private theorem ok_root_2_5_4_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix794 = some suffix795 := by decide +kernel

private theorem ok_root_2_5_4_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix795 = some suffix796 := by decide +kernel

private theorem ok_root_2_5_4_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix796 = some suffix829 := by decide +kernel

private theorem ok_root_2_5_4_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix829 = some suffix862 := by decide +kernel

private theorem ok_root_2_5_4_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix862 = some suffix895 := by decide +kernel

private theorem ok_root_2_5_4_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix895 = some suffix896 := by decide +kernel

private theorem ok_root_2_5_4_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix896 = some suffix925 := by decide +kernel

private theorem ok_root_2_5_4_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix925 = some suffix947 := by decide +kernel

private theorem ok_root_2_5_4_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix947 = some suffix980 := by decide +kernel

private theorem ok_root_2_5_4_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix980 = some suffix981 := by decide +kernel

private theorem ok_root_2_5_4_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix981 = some suffix982 := by decide +kernel

private theorem ok_root_2_5_4_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_2_5_4_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix983 = some suffix1016 := by decide +kernel

private theorem ok_root_2_5_4_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1016 = some suffix1017 := by decide +kernel

private theorem ok_root_2_5_4_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1017 = some suffix1018 := by decide +kernel

private theorem ok_root_2_5_4_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1018 = some suffix1019 := by decide +kernel

private theorem ok_root_2_5_4_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1019 = some suffix1046 := by decide +kernel

private theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.l suffix691 = some suffix1046 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.l suffix692 = some suffix1046
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_5_4_b20_b0
            · exact ok_root_2_5_4_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
            · exact ok_root_2_5_4_b20_b2
            · exact ok_root_2_5_4_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_5_4_b20_b4
            · exact ok_root_2_5_4_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_2_5_4_b20_b6
            · exact ok_root_2_5_4_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_5_4_b20_b8
            · exact ok_root_2_5_4_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_5_4_b20_b10
            · exact ok_root_2_5_4_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_2_5_4_b20_b12
            · exact ok_root_2_5_4_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_2_5_4_b20_b14
            · exact ok_root_2_5_4_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_5_4_b20_b16
            · exact ok_root_2_5_4_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
            · exact ok_root_2_5_4_b20_b18
            · exact ok_root_2_5_4_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_2_5_4_b20_b20
            · exact ok_root_2_5_4_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_2_5_4_b20_b22
            · exact ok_root_2_5_4_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_2_5_4_b20_b24
            · exact ok_root_2_5_4_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_2_5_4_b20_b26
            · exact ok_root_2_5_4_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_2_5_4_b20_b28
            · exact ok_root_2_5_4_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
            · exact ok_root_2_5_4_b20_b30
            · exact ok_root_2_5_4_b20_b31

private theorem ok_root_2_5_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_2_5_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1048 = some suffix1049 := by decide +kernel

private theorem ok_root_2_5_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1049 = some suffix1050 := by decide +kernel

private theorem ok_root_2_5_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_2_5_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_2_5_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1052 = some suffix1053 := by decide +kernel

private theorem ok_root_2_5_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1053 = some suffix1054 := by decide +kernel

private theorem ok_root_2_5_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1054 = some suffix1055 := by decide +kernel

private theorem ok_root_2_5_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1055 = some suffix1056 := by decide +kernel

private theorem ok_root_2_5_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1056 = some suffix1057 := by decide +kernel

private theorem ok_root_2_5_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1057 = some suffix1058 := by decide +kernel

private theorem ok_root_2_5_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_2_5_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1059 = some suffix1060 := by decide +kernel

private theorem ok_root_2_5_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_2_5_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l suffix1061 = some suffix1062 := by decide +kernel

private theorem ok_root_2_5_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r suffix1062 = some suffix1063 := by decide +kernel

private theorem ok_root_2_5_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1063 = some suffix1096 := by decide +kernel

private theorem ok_root_2_5_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1096 = some suffix1097 := by decide +kernel

private theorem ok_root_2_5_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1097 = some suffix1130 := by decide +kernel

private theorem ok_root_2_5_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1130 = some suffix1163 := by decide +kernel

private theorem ok_root_2_5_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1163 = some suffix1192 := by decide +kernel

private theorem ok_root_2_5_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1192 = some suffix1193 := by decide +kernel

private theorem ok_root_2_5_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1193 = some suffix1226 := by decide +kernel

private theorem ok_root_2_5_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1226 = some suffix1255 := by decide +kernel

private theorem ok_root_2_5_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1255 = some suffix1256 := by decide +kernel

private theorem ok_root_2_5_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1256 = some suffix1257 := by decide +kernel

private theorem ok_root_2_5_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1257 = some suffix1290 := by decide +kernel

private theorem ok_root_2_5_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1290 = some suffix1323 := by decide +kernel

private theorem ok_root_2_5_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1323 = some suffix1354 := by decide +kernel

private theorem ok_root_2_5_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1354 = some suffix1355 := by decide +kernel

private theorem ok_root_2_5_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l suffix1355 = some suffix1388 := by decide +kernel

private theorem ok_root_2_5_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r suffix1388 = some suffix1421 := by decide +kernel

private theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.r suffix1046 = some suffix1421 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_6.l T3_2.r T4_5.l T5_4.r suffix1047 = some suffix1421
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_2_5_4_b21_b0
            · exact ok_root_2_5_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_5_4_b21_b2
            · exact ok_root_2_5_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
            · exact ok_root_2_5_4_b21_b4
            · exact ok_root_2_5_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1054)
            · exact ok_root_2_5_4_b21_b6
            · exact ok_root_2_5_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
            · exact ok_root_2_5_4_b21_b8
            · exact ok_root_2_5_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_2_5_4_b21_b10
            · exact ok_root_2_5_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_5_4_b21_b12
            · exact ok_root_2_5_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1062)
            · exact ok_root_2_5_4_b21_b14
            · exact ok_root_2_5_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1096)
            · exact ok_root_2_5_4_b21_b16
            · exact ok_root_2_5_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_2_5_4_b21_b18
            · exact ok_root_2_5_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
            · exact ok_root_2_5_4_b21_b20
            · exact ok_root_2_5_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
            · exact ok_root_2_5_4_b21_b22
            · exact ok_root_2_5_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
            · exact ok_root_2_5_4_b21_b24
            · exact ok_root_2_5_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
            · exact ok_root_2_5_4_b21_b26
            · exact ok_root_2_5_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_2_5_4_b21_b28
            · exact ok_root_2_5_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
            · exact ok_root_2_5_4_b21_b30
            · exact ok_root_2_5_4_b21_b31

private theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_2.r T4_5.r T5_4.l suffix1421 = some suffix1565 := by decide +kernel

private theorem ok_root_2_5_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix1566 = some suffix1567 := by decide +kernel

private theorem ok_root_2_5_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix1567 = some suffix1568 := by decide +kernel

private theorem ok_root_2_5_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix1568 = some suffix1569 := by decide +kernel

private theorem ok_root_2_5_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_5_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix1569 = some suffix1570 := by decide +kernel

private theorem ok_root_2_5_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix1570 = some suffix1571 := by decide +kernel

private theorem ok_root_2_5_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix1571 = some suffix1572 := by decide +kernel

private theorem ok_root_2_5_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix1572 = some suffix1572 := by decide +kernel

private theorem ok_root_2_5_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix1572 = some suffix1573 := by decide +kernel

private theorem ok_root_2_5_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix1573 = some suffix1574 := by decide +kernel

private theorem ok_root_2_5_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix1574 = some suffix1574 := by decide +kernel

private theorem ok_root_2_5_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix1574 = some suffix1574 := by decide +kernel

private theorem ok_root_2_5_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix1574 = some suffix1575 := by decide +kernel

private theorem ok_root_2_5_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix1575 = some suffix1576 := by decide +kernel

private theorem ok_root_2_5_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix1576 = some suffix1577 := by decide +kernel

private theorem ok_root_2_5_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.l T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix1577 = some suffix1577 := by decide +kernel

private theorem ok_root_2_5_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.l suffix1577 = some suffix1610 := by decide +kernel

private theorem ok_root_2_5_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.r.l T5_4.r.r suffix1610 = some suffix1641 := by decide +kernel

private theorem ok_root_2_5_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.l suffix1641 = some suffix1642 := by decide +kernel

private theorem ok_root_2_5_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.l T4_5.r.r T5_4.r.r suffix1642 = some suffix1643 := by decide +kernel

private theorem ok_root_2_5_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.l suffix1643 = some suffix1676 := by decide +kernel

private theorem ok_root_2_5_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.r.l T5_4.r.r suffix1676 = some suffix1709 := by decide +kernel

private theorem ok_root_2_5_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.l suffix1709 = some suffix1710 := by decide +kernel

private theorem ok_root_2_5_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.l T3_2.r.r T4_5.r.r T5_4.r.r suffix1710 = some suffix1711 := by decide +kernel

private theorem ok_root_2_5_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.l suffix1711 = some suffix1744 := by decide +kernel

private theorem ok_root_2_5_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.r.l T5_4.r.r suffix1744 = some suffix1775 := by decide +kernel

private theorem ok_root_2_5_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.l suffix1775 = some suffix1776 := by decide +kernel

private theorem ok_root_2_5_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.l T4_5.r.r T5_4.r.r suffix1776 = some suffix1777 := by decide +kernel

private theorem ok_root_2_5_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.l suffix1777 = some suffix1810 := by decide +kernel

private theorem ok_root_2_5_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.r.l T5_4.r.r suffix1810 = some suffix1843 := by decide +kernel

private theorem ok_root_2_5_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.l suffix1843 = some suffix1844 := by decide +kernel

private theorem ok_root_2_5_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_0.r.r T2_6.l.r T3_2.r.r T4_5.r.r T5_4.r.r suffix1844 = some suffix1845 := by decide +kernel

private theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_2.r T4_5.r T5_4.r suffix1565 = some suffix1845 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_6.l T3_2.r T4_5.r T5_4.r suffix1566 = some suffix1845
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1569)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_5_4_b23_b0
            · exact ok_root_2_5_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1569)
            · exact ok_root_2_5_4_b23_b2
            · exact ok_root_2_5_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1570)
            · exact ok_root_2_5_4_b23_b4
            · exact ok_root_2_5_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_5_4_b23_b6
            · exact ok_root_2_5_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_2_5_4_b23_b8
            · exact ok_root_2_5_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_2_5_4_b23_b10
            · exact ok_root_2_5_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1575)
            · exact ok_root_2_5_4_b23_b12
            · exact ok_root_2_5_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
            · exact ok_root_2_5_4_b23_b14
            · exact ok_root_2_5_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1711)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1610)
            · exact ok_root_2_5_4_b23_b16
            · exact ok_root_2_5_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1642)
            · exact ok_root_2_5_4_b23_b18
            · exact ok_root_2_5_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_2_5_4_b23_b20
            · exact ok_root_2_5_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1710)
            · exact ok_root_2_5_4_b23_b22
            · exact ok_root_2_5_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1744)
            · exact ok_root_2_5_4_b23_b24
            · exact ok_root_2_5_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
            · exact ok_root_2_5_4_b23_b26
            · exact ok_root_2_5_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_2_5_4_b23_b28
            · exact ok_root_2_5_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1844)
            · exact ok_root_2_5_4_b23_b30
            · exact ok_root_2_5_4_b23_b31

private theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_2.l T4_5.l T5_4.l suffix1845 = some suffix1846 := by decide +kernel

private theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_2.l T4_5.l T5_4.r suffix1846 = some suffix1853 := by decide +kernel

private theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_2.l T4_5.r T5_4.l suffix1853 = some suffix1854 := by decide +kernel

private theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_2.l T4_5.r T5_4.r suffix1854 = some suffix1857 := by decide +kernel

private theorem ok_root_2_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_2.r T4_5.l T5_4.l suffix1857 = some suffix1864 := by decide +kernel

private theorem ok_root_2_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_2.r T4_5.l T5_4.r suffix1864 = some suffix1887 := by decide +kernel

private theorem ok_root_2_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_2.r T4_5.r T5_4.l suffix1887 = some suffix1890 := by decide +kernel

private theorem ok_root_2_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_2.r T4_5.r T5_4.r suffix1890 = some suffix1907 := by decide +kernel

private theorem ok_root_2_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_2.v).add T4_5.v).add T5_4.v) T1_0 T2_6 T3_2 T4_5 T5_4 suffix142 = some suffix1907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_6 T3_2 T4_5 T5_4 suffix143 = some suffix1907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix163)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_5_4_b0
            · exact ok_root_2_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix154)
            · exact ok_root_2_5_4_b2
            · exact ok_root_2_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix160)
            · exact ok_root_2_5_4_b4
            · exact ok_root_2_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix162)
            · exact ok_root_2_5_4_b6
            · exact ok_root_2_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix164)
            · exact ok_root_2_5_4_b8
            · exact ok_root_2_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_2_5_4_b10
            · exact ok_root_2_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_2_5_4_b12
            · exact ok_root_2_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
            · exact ok_root_2_5_4_b14
            · exact ok_root_2_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_2_5_4_b16
            · exact ok_root_2_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_2_5_4_b18
            · exact ok_root_2_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_5_4_b20
            · exact ok_root_2_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_2_5_4_b22
            · exact ok_root_2_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
            · exact ok_root_2_5_4_b24
            · exact ok_root_2_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1854)
            · exact ok_root_2_5_4_b26
            · exact ok_root_2_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_2_5_4_b28
            · exact ok_root_2_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1890)
            · exact ok_root_2_5_4_b30
            · exact ok_root_2_5_4_b31

private theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix1907 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix1938 = some suffix1938 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix132 = some suffix1938 := by
  have h12 : allH [] run_root_2_5 suffix1938 = some suffix1938 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1938 = some suffix1946 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1946 = some suffix1946 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1946 = some suffix1946 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1946 = some suffix1946 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1946 = some suffix1946 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1946 = some suffix1948 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix52 = some suffix1948 := by
  have h12 : allH [] run_root_2 suffix1948 = some suffix1948 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add v.v) T1_0 T2_6 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1948 = some suffix1949 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1949 = some suffix1949 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1949 = some suffix1950 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix1950 = some suffix1952 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix1952 = some suffix1958 := by decide +kernel

private noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add T4_5.v).add v.v) T1_0 T2_6 T3_3 T4_5 v

private theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix1958 = some suffix1958 := by decide +kernel

private theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix1958 = some suffix1958 := by decide +kernel

private theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix1958 = some suffix1958 := by decide +kernel

private theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix1958 = some suffix1959 := by decide +kernel

private theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.l suffix1960 = some suffix1960 := by decide +kernel

private theorem ok_root_3_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.l T5_4.r suffix1960 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.l T4_5.r T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.l T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.l T3_3.r T4_5.r T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.l T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.l T4_5.r T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.l T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.l suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_6.r T3_3.r T4_5.r T5_4.r suffix1961 = some suffix1961 := by decide +kernel

private theorem ok_root_3_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.l suffix1961 = some suffix1999 := by decide +kernel

private theorem ok_root_3_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.l T5_4.r suffix1999 = some suffix2151 := by decide +kernel

private theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.l suffix2151 = some suffix2180 := by decide +kernel

private theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.l T4_5.r T5_4.r suffix2180 = some suffix2336 := by decide +kernel

private theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.l suffix2336 = some suffix2336 := by decide +kernel

private theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.l T5_4.r suffix2336 = some suffix2337 := by decide +kernel

private theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.l suffix2337 = some suffix2337 := by decide +kernel

private theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.l T3_3.r T4_5.r T5_4.r suffix2337 = some suffix2339 := by decide +kernel

private theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.l suffix2339 = some suffix2340 := by decide +kernel

private theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.l T5_4.r suffix2340 = some suffix2353 := by decide +kernel

private theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.l suffix2353 = some suffix2354 := by decide +kernel

private theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.l T4_5.r T5_4.r suffix2354 = some suffix2364 := by decide +kernel

private theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.l suffix2364 = some suffix2364 := by decide +kernel

private theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.l T5_4.r suffix2364 = some suffix2364 := by decide +kernel

private theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.l suffix2364 = some suffix2364 := by decide +kernel

private theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_6.r T3_3.r T4_5.r T5_4.r suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_0 T2_6 T3_3 T4_5 T5_4 suffix1959 = some suffix2365 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_6 T3_3 T4_5 T5_4 suffix1960 = some suffix2365
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1960)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1961)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2339)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2336)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

private theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix2365 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix2396 = some suffix2396 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix1958 = some suffix2396 := by
  have h12 : allH [] run_root_3_5 suffix2396 = some suffix2396 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2396 = some suffix2405 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2405 = some suffix2405 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix2405 = some suffix2405 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix2405 = some suffix2405 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix2405 = some suffix2410 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix2410 = some suffix2426 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1948 = some suffix2426 := by
  have h12 : allH [] run_root_3 suffix2426 = some suffix2426 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_4.v).add v.v) T1_0 T2_6 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix2426 = some suffix2434 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix2434 = some suffix2434 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix2434 = some suffix2434 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix2434 = some suffix2434 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix2434 = some suffix2434 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix2434 = some suffix2436 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix2436 = some suffix2438 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix2438 = some suffix2438 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix2438 = some suffix2438 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix2438 = some suffix2438 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix2438 = some suffix2464 := by decide +kernel

private noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_4.v).add T4_11.v).add v.v) T1_0 T2_6 T3_4 T4_11 v

private theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix2464 = some suffix2465 := by decide +kernel

private theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix2465 = some suffix2478 := by decide +kernel

private theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.l suffix2479 = some suffix2486 := by decide +kernel

private theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.l T4_11.l T5_2.r suffix2486 = some suffix2487 := by decide +kernel

private theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.l T4_11.r T5_2.l suffix2487 = some suffix2488 := by decide +kernel

private theorem ok_root_4_11_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.l T4_11.r T5_2.r suffix2488 = some suffix2488 := by decide +kernel

private theorem ok_root_4_11_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.r T4_11.l T5_2.l suffix2488 = some suffix2492 := by decide +kernel

private theorem ok_root_4_11_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.r T4_11.l T5_2.r suffix2492 = some suffix2493 := by decide +kernel

private theorem ok_root_4_11_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_4.r T4_11.r T5_2.l suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_4_11_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_4.r T4_11.r T5_2.r suffix2494 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_4.l T4_11.l T5_2.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_4.l T4_11.l T5_2.r suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_4.l T4_11.r T5_2.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_4.l T4_11.r T5_2.r suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_4.r T4_11.l T5_2.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_4.r T4_11.l T5_2.r suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_4.r T4_11.r T5_2.l suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_4.r T4_11.r T5_2.r suffix2495 = some suffix2495 := by decide +kernel

private theorem ok_root_4_11_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_4.l T4_11.l T5_2.l suffix2495 = some suffix2656 := by decide +kernel

private theorem ok_root_4_11_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_4.l T4_11.l T5_2.r suffix2656 = some suffix2821 := by decide +kernel

private theorem ok_root_4_11_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_4.l T4_11.r T5_2.l suffix2821 = some suffix2876 := by decide +kernel

private theorem ok_root_4_11_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_4.l T4_11.r T5_2.r suffix2876 = some suffix2955 := by decide +kernel

private theorem ok_root_4_11_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_4.r T4_11.l T5_2.l suffix2955 = some suffix3042 := by decide +kernel

private theorem ok_root_4_11_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_4.r T4_11.l T5_2.r suffix3042 = some suffix3176 := by decide +kernel

private theorem ok_root_4_11_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_4.r T4_11.r T5_2.l suffix3176 = some suffix3222 := by decide +kernel

private theorem ok_root_4_11_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_4.r T4_11.r T5_2.r suffix3222 = some suffix3307 := by decide +kernel

private theorem ok_root_4_11_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_4.l T4_11.l T5_2.l suffix3307 = some suffix3308 := by decide +kernel

private theorem ok_root_4_11_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_4.l T4_11.l T5_2.r suffix3308 = some suffix3309 := by decide +kernel

private theorem ok_root_4_11_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_4.l T4_11.r T5_2.l suffix3309 = some suffix3310 := by decide +kernel

private theorem ok_root_4_11_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_4.l T4_11.r T5_2.r suffix3310 = some suffix3311 := by decide +kernel

private theorem ok_root_4_11_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_4.r T4_11.l T5_2.l suffix3311 = some suffix3312 := by decide +kernel

private theorem ok_root_4_11_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_4.r T4_11.l T5_2.r suffix3312 = some suffix3313 := by decide +kernel

private theorem ok_root_4_11_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_4.r T4_11.r T5_2.l suffix3313 = some suffix3314 := by decide +kernel

private theorem ok_root_4_11_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_4.r T4_11.r T5_2.r suffix3314 = some suffix3315 := by decide +kernel

private theorem ok_root_4_11_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_4.v).add T4_11.v).add T5_2.v) T1_0 T2_6 T3_4 T4_11 T5_2 suffix2478 = some suffix3315 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_6 T3_4 T4_11 T5_2 suffix2479 = some suffix3315
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2486)
            · exact ok_root_4_11_2_b0
            · exact ok_root_4_11_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
            · exact ok_root_4_11_2_b2
            · exact ok_root_4_11_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_4_11_2_b4
            · exact ok_root_4_11_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_4_11_2_b6
            · exact ok_root_4_11_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_4_11_2_b8
            · exact ok_root_4_11_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_4_11_2_b10
            · exact ok_root_4_11_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_4_11_2_b12
            · exact ok_root_4_11_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
            · exact ok_root_4_11_2_b14
            · exact ok_root_4_11_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
            · exact ok_root_4_11_2_b16
            · exact ok_root_4_11_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_4_11_2_b18
            · exact ok_root_4_11_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
            · exact ok_root_4_11_2_b20
            · exact ok_root_4_11_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
            · exact ok_root_4_11_2_b22
            · exact ok_root_4_11_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3311)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_4_11_2_b24
            · exact ok_root_4_11_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3310)
            · exact ok_root_4_11_2_b26
            · exact ok_root_4_11_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3312)
            · exact ok_root_4_11_2_b28
            · exact ok_root_4_11_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3314)
            · exact ok_root_4_11_2_b30
            · exact ok_root_4_11_2_b31

private theorem ok_root_4_11_3 : run_root_4_11 T5_3 suffix3315 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_4 : run_root_4_11 T5_4 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_5 : run_root_4_11 T5_5 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_6 : run_root_4_11 T5_6 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_7 : run_root_4_11 T5_7 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_8 : run_root_4_11 T5_8 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_9 : run_root_4_11 T5_9 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_10 : run_root_4_11 T5_10 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11_11 : run_root_4_11 T5_11 suffix3381 = some suffix3381 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix2464 = some suffix3381 := by
  have h12 : allH [] run_root_4_11 suffix3381 = some suffix3381 := rfl
  have h11 := prepend (f := run_root_4_11) ok_root_4_11_11 h12
  have h10 := prepend (f := run_root_4_11) ok_root_4_11_10 h11
  have h9 := prepend (f := run_root_4_11) ok_root_4_11_9 h10
  have h8 := prepend (f := run_root_4_11) ok_root_4_11_8 h9
  have h7 := prepend (f := run_root_4_11) ok_root_4_11_7 h8
  have h6 := prepend (f := run_root_4_11) ok_root_4_11_6 h7
  have h5 := prepend (f := run_root_4_11) ok_root_4_11_5 h6
  have h4 := prepend (f := run_root_4_11) ok_root_4_11_4 h5
  have h3 := prepend (f := run_root_4_11) ok_root_4_11_3 h4
  have h2 := prepend (f := run_root_4_11) ok_root_4_11_2 h3
  have h1 := prepend (f := run_root_4_11) ok_root_4_11_1 h2
  have h0 := prepend (f := run_root_4_11) ok_root_4_11_0 h1
  exact h0

private theorem ok_root_4 : run_root T3_4 suffix2426 = some suffix3381 := by
  have h12 : allH [] run_root_4 suffix3381 = some suffix3381 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3381 = some suffix3399 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3399 = some suffix3404 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3404 = some suffix3428 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3428 = some suffix3455 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3455 = some suffix3610 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_6.v).add T3_10.v).add v.v) T1_0 T2_6 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix3610 = some suffix3610 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix3610 = some suffix3610 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix3610 = some suffix3610 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix3610 = some suffix3610 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix3610 = some suffix3610 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix3610 = some suffix3612 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix3612 = some suffix3617 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix3617 = some suffix3634 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix3634 = some suffix3708 := by decide +kernel

private noncomputable def run_root_10_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_10.v).add T4_9.v).add v.v) T1_0 T2_6 T3_10 T4_9 v

private theorem ok_root_10_9_0 : run_root_10_9 T5_0 suffix3708 = some suffix3708 := by decide +kernel

private theorem ok_root_10_9_1 : run_root_10_9 T5_1 suffix3708 = some suffix3716 := by decide +kernel

private theorem ok_root_10_9_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_10.l T4_9.l T5_2.l suffix3717 = some suffix3733 := by decide +kernel

private theorem ok_root_10_9_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_10.l T4_9.l T5_2.r suffix3733 = some suffix3740 := by decide +kernel

private theorem ok_root_10_9_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_10.l T4_9.r T5_2.l suffix3740 = some suffix3741 := by decide +kernel

private theorem ok_root_10_9_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_10.l T4_9.r T5_2.r suffix3741 = some suffix3742 := by decide +kernel

private theorem ok_root_10_9_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_6.l T3_10.r T4_9.l T5_2.l suffix3742 = some suffix3743 := by decide +kernel

private theorem ok_root_10_9_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_6.l T3_10.r T4_9.l T5_2.r suffix3743 = some suffix3744 := by decide +kernel

private theorem ok_root_10_9_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_6.l T3_10.r T4_9.r T5_2.l suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_10_9_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_6.l T3_10.r T4_9.r T5_2.r suffix3745 = some suffix3745 := by decide +kernel

private theorem ok_root_10_9_2_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.l.l suffix3746 = some suffix3747 := by decide +kernel

private theorem ok_root_10_9_2_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.l.r suffix3747 = some suffix3748 := by decide +kernel

private theorem ok_root_10_9_2_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.l.l suffix3748 = some suffix3749 := by decide +kernel

private theorem ok_root_10_9_2_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.l.r suffix3749 = some suffix3750 := by decide +kernel

private theorem ok_root_10_9_2_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.l.l suffix3750 = some suffix3751 := by decide +kernel

private theorem ok_root_10_9_2_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.l.r suffix3751 = some suffix3752 := by decide +kernel

private theorem ok_root_10_9_2_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.l.l suffix3752 = some suffix3753 := by decide +kernel

private theorem ok_root_10_9_2_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.l.r suffix3753 = some suffix3754 := by decide +kernel

private theorem ok_root_10_9_2_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.l.l suffix3754 = some suffix3755 := by decide +kernel

private theorem ok_root_10_9_2_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.l.r suffix3755 = some suffix3756 := by decide +kernel

private theorem ok_root_10_9_2_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.l.l suffix3756 = some suffix3757 := by decide +kernel

private theorem ok_root_10_9_2_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.l.r suffix3757 = some suffix3790 := by decide +kernel

private theorem ok_root_10_9_2_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.l.l suffix3790 = some suffix3791 := by decide +kernel

private theorem ok_root_10_9_2_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.l.r suffix3791 = some suffix3802 := by decide +kernel

private theorem ok_root_10_9_2_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.l.l suffix3802 = some suffix3803 := by decide +kernel

private theorem ok_root_10_9_2_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.l.r suffix3803 = some suffix3831 := by decide +kernel

private theorem ok_root_10_9_2_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.l.l suffix3831 = some suffix3832 := by decide +kernel

private theorem ok_root_10_9_2_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.l.r suffix3832 = some suffix3833 := by decide +kernel

private theorem ok_root_10_9_2_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.l.l suffix3833 = some suffix3838 := by decide +kernel

private theorem ok_root_10_9_2_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.l.r suffix3838 = some suffix3867 := by decide +kernel

private theorem ok_root_10_9_2_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.l.l suffix3867 = some suffix3868 := by decide +kernel

private theorem ok_root_10_9_2_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.l.r suffix3868 = some suffix3869 := by decide +kernel

private theorem ok_root_10_9_2_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.l.l suffix3869 = some suffix3870 := by decide +kernel

private theorem ok_root_10_9_2_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.l.r suffix3870 = some suffix3894 := by decide +kernel

private theorem ok_root_10_9_2_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.l.l suffix3894 = some suffix3895 := by decide +kernel

private theorem ok_root_10_9_2_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.l.r suffix3895 = some suffix3928 := by decide +kernel

private theorem ok_root_10_9_2_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.l.l suffix3928 = some suffix3929 := by decide +kernel

private theorem ok_root_10_9_2_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.l.r suffix3929 = some suffix3962 := by decide +kernel

private theorem ok_root_10_9_2_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.l.l suffix3962 = some suffix3963 := by decide +kernel

private theorem ok_root_10_9_2_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.l.r suffix3963 = some suffix3988 := by decide +kernel

private theorem ok_root_10_9_2_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.l.l suffix3988 = some suffix3989 := by decide +kernel

private theorem ok_root_10_9_2_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.l.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.l.r suffix3989 = some suffix4022 := by decide +kernel

private theorem ok_root_10_9_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_10.l T4_9.l T5_2.l suffix3745 = some suffix4022 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_6.r T3_10.l T4_9.l T5_2.l suffix3746 = some suffix4022
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3754)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
            · exact ok_root_10_9_2_b8_b0
            · exact ok_root_10_9_2_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
            · exact ok_root_10_9_2_b8_b2
            · exact ok_root_10_9_2_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3751)
            · exact ok_root_10_9_2_b8_b4
            · exact ok_root_10_9_2_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3753)
            · exact ok_root_10_9_2_b8_b6
            · exact ok_root_10_9_2_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3755)
            · exact ok_root_10_9_2_b8_b8
            · exact ok_root_10_9_2_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_10_9_2_b8_b10
            · exact ok_root_10_9_2_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3791)
            · exact ok_root_10_9_2_b8_b12
            · exact ok_root_10_9_2_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_10_9_2_b8_b14
            · exact ok_root_10_9_2_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3894)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3832)
            · exact ok_root_10_9_2_b8_b16
            · exact ok_root_10_9_2_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3838)
            · exact ok_root_10_9_2_b8_b18
            · exact ok_root_10_9_2_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3868)
            · exact ok_root_10_9_2_b8_b20
            · exact ok_root_10_9_2_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
            · exact ok_root_10_9_2_b8_b22
            · exact ok_root_10_9_2_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3895)
            · exact ok_root_10_9_2_b8_b24
            · exact ok_root_10_9_2_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
            · exact ok_root_10_9_2_b8_b26
            · exact ok_root_10_9_2_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
            · exact ok_root_10_9_2_b8_b28
            · exact ok_root_10_9_2_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3989)
            · exact ok_root_10_9_2_b8_b30
            · exact ok_root_10_9_2_b8_b31

private theorem ok_root_10_9_2_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.l suffix4023 = some suffix4024 := by decide +kernel

private theorem ok_root_10_9_2_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.r suffix4024 = some suffix4025 := by decide +kernel

private theorem ok_root_10_9_2_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.l suffix4025 = some suffix4026 := by decide +kernel

private theorem ok_root_10_9_2_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.r suffix4026 = some suffix4027 := by decide +kernel

private theorem ok_root_10_9_2_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.l suffix4027 = some suffix4028 := by decide +kernel

private theorem ok_root_10_9_2_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.r suffix4028 = some suffix4028 := by decide +kernel

private theorem ok_root_10_9_2_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.l suffix4028 = some suffix4031 := by decide +kernel

private theorem ok_root_10_9_2_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.r suffix4031 = some suffix4031 := by decide +kernel

private theorem ok_root_10_9_2_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.l suffix4031 = some suffix4060 := by decide +kernel

private theorem ok_root_10_9_2_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.r suffix4060 = some suffix4061 := by decide +kernel

private theorem ok_root_10_9_2_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.l suffix4061 = some suffix4094 := by decide +kernel

private theorem ok_root_10_9_2_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.r suffix4094 = some suffix4095 := by decide +kernel

private theorem ok_root_10_9_2_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.l suffix4095 = some suffix4109 := by decide +kernel

private theorem ok_root_10_9_2_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.r suffix4109 = some suffix4110 := by decide +kernel

private theorem ok_root_10_9_2_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.l suffix4110 = some suffix4133 := by decide +kernel

private theorem ok_root_10_9_2_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.r suffix4133 = some suffix4137 := by decide +kernel

private theorem ok_root_10_9_2_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.l suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_10_9_2_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.r suffix4138 = some suffix4139 := by decide +kernel

private theorem ok_root_10_9_2_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_10_9_2_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.r suffix4140 = some suffix4141 := by decide +kernel

private theorem ok_root_10_9_2_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.l suffix4141 = some suffix4154 := by decide +kernel

private theorem ok_root_10_9_2_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.r suffix4154 = some suffix4155 := by decide +kernel

private theorem ok_root_10_9_2_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.l suffix4155 = some suffix4175 := by decide +kernel

private theorem ok_root_10_9_2_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_10_9_2_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.l suffix4176 = some suffix4209 := by decide +kernel

private theorem ok_root_10_9_2_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.r suffix4209 = some suffix4210 := by decide +kernel

private theorem ok_root_10_9_2_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.l suffix4210 = some suffix4243 := by decide +kernel

private theorem ok_root_10_9_2_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.r suffix4243 = some suffix4244 := by decide +kernel

private theorem ok_root_10_9_2_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.l suffix4244 = some suffix4276 := by decide +kernel

private theorem ok_root_10_9_2_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.r suffix4276 = some suffix4292 := by decide +kernel

private theorem ok_root_10_9_2_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.l suffix4292 = some suffix4325 := by decide +kernel

private theorem ok_root_10_9_2_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.r suffix4325 = some suffix4352 := by decide +kernel

private theorem ok_root_10_9_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_10.l T4_9.l T5_2.r suffix4022 = some suffix4352 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_6.r T3_10.l T4_9.l T5_2.r suffix4023 = some suffix4352
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4027)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
            · exact ok_root_10_9_2_b9_b0
            · exact ok_root_10_9_2_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4026)
            · exact ok_root_10_9_2_b9_b2
            · exact ok_root_10_9_2_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4028)
            · exact ok_root_10_9_2_b9_b4
            · exact ok_root_10_9_2_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
            · exact ok_root_10_9_2_b9_b6
            · exact ok_root_10_9_2_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4060)
            · exact ok_root_10_9_2_b9_b8
            · exact ok_root_10_9_2_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_10_9_2_b9_b10
            · exact ok_root_10_9_2_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4109)
            · exact ok_root_10_9_2_b9_b12
            · exact ok_root_10_9_2_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4133)
            · exact ok_root_10_9_2_b9_b14
            · exact ok_root_10_9_2_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_10_9_2_b9_b16
            · exact ok_root_10_9_2_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_10_9_2_b9_b18
            · exact ok_root_10_9_2_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4154)
            · exact ok_root_10_9_2_b9_b20
            · exact ok_root_10_9_2_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_10_9_2_b9_b22
            · exact ok_root_10_9_2_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4209)
            · exact ok_root_10_9_2_b9_b24
            · exact ok_root_10_9_2_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_10_9_2_b9_b26
            · exact ok_root_10_9_2_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4276)
            · exact ok_root_10_9_2_b9_b28
            · exact ok_root_10_9_2_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
            · exact ok_root_10_9_2_b9_b30
            · exact ok_root_10_9_2_b9_b31

private theorem ok_root_10_9_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_10.l T4_9.r T5_2.l suffix4352 = some suffix4519 := by decide +kernel

private theorem ok_root_10_9_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.r.l T5_2.r.l suffix4520 = some suffix4521 := by decide +kernel

private theorem ok_root_10_9_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.r.l T5_2.r.r suffix4521 = some suffix4522 := by decide +kernel

private theorem ok_root_10_9_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.r.r T5_2.r.l suffix4522 = some suffix4523 := by decide +kernel

private theorem ok_root_10_9_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.l T4_9.r.r T5_2.r.r suffix4523 = some suffix4523 := by decide +kernel

private theorem ok_root_10_9_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.r.l T5_2.r.l suffix4523 = some suffix4524 := by decide +kernel

private theorem ok_root_10_9_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.r.l T5_2.r.r suffix4524 = some suffix4524 := by decide +kernel

private theorem ok_root_10_9_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.r.r T5_2.r.l suffix4524 = some suffix4525 := by decide +kernel

private theorem ok_root_10_9_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.l T3_10.l.r T4_9.r.r T5_2.r.r suffix4525 = some suffix4525 := by decide +kernel

private theorem ok_root_10_9_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.r.l T5_2.r.l suffix4525 = some suffix4557 := by decide +kernel

private theorem ok_root_10_9_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.r.l T5_2.r.r suffix4557 = some suffix4558 := by decide +kernel

private theorem ok_root_10_9_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.r.r T5_2.r.l suffix4558 = some suffix4559 := by decide +kernel

private theorem ok_root_10_9_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.l T4_9.r.r T5_2.r.r suffix4559 = some suffix4560 := by decide +kernel

private theorem ok_root_10_9_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.r.l T5_2.r.l suffix4560 = some suffix4590 := by decide +kernel

private theorem ok_root_10_9_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.r.l T5_2.r.r suffix4590 = some suffix4601 := by decide +kernel

private theorem ok_root_10_9_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.r.r T5_2.r.l suffix4601 = some suffix4602 := by decide +kernel

private theorem ok_root_10_9_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.l T2_6.r.r T3_10.l.r T4_9.r.r T5_2.r.r suffix4602 = some suffix4603 := by decide +kernel

private theorem ok_root_10_9_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.r.l T5_2.r.l suffix4603 = some suffix4604 := by decide +kernel

private theorem ok_root_10_9_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.r.l T5_2.r.r suffix4604 = some suffix4605 := by decide +kernel

private theorem ok_root_10_9_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.r.r T5_2.r.l suffix4605 = some suffix4606 := by decide +kernel

private theorem ok_root_10_9_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.l T4_9.r.r T5_2.r.r suffix4606 = some suffix4606 := by decide +kernel

private theorem ok_root_10_9_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.r.l T5_2.r.l suffix4606 = some suffix4622 := by decide +kernel

private theorem ok_root_10_9_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.r.l T5_2.r.r suffix4622 = some suffix4623 := by decide +kernel

private theorem ok_root_10_9_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.r.r T5_2.r.l suffix4623 = some suffix4624 := by decide +kernel

private theorem ok_root_10_9_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.l T3_10.l.r T4_9.r.r T5_2.r.r suffix4624 = some suffix4624 := by decide +kernel

private theorem ok_root_10_9_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.r.l T5_2.r.l suffix4624 = some suffix4657 := by decide +kernel

private theorem ok_root_10_9_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.r.l T5_2.r.r suffix4657 = some suffix4688 := by decide +kernel

private theorem ok_root_10_9_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.r.r T5_2.r.l suffix4688 = some suffix4712 := by decide +kernel

private theorem ok_root_10_9_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.l T4_9.r.r T5_2.r.r suffix4712 = some suffix4713 := by decide +kernel

private theorem ok_root_10_9_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.r.l T5_2.r.l suffix4713 = some suffix4746 := by decide +kernel

private theorem ok_root_10_9_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.r.l T5_2.r.r suffix4746 = some suffix4777 := by decide +kernel

private theorem ok_root_10_9_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.r.r T5_2.r.l suffix4777 = some suffix4802 := by decide +kernel

private theorem ok_root_10_9_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_0.l.r T2_6.r.r T3_10.l.r T4_9.r.r T5_2.r.r suffix4802 = some suffix4822 := by decide +kernel

private theorem ok_root_10_9_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_10.l T4_9.r T5_2.r suffix4519 = some suffix4822 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_6.r T3_10.l T4_9.r T5_2.r suffix4520 = some suffix4822
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4603)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4525)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_10_9_2_b11_b0
            · exact ok_root_10_9_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4523)
            · exact ok_root_10_9_2_b11_b2
            · exact ok_root_10_9_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4524)
            · exact ok_root_10_9_2_b11_b4
            · exact ok_root_10_9_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4525)
            · exact ok_root_10_9_2_b11_b6
            · exact ok_root_10_9_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4557)
            · exact ok_root_10_9_2_b11_b8
            · exact ok_root_10_9_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_10_9_2_b11_b10
            · exact ok_root_10_9_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4590)
            · exact ok_root_10_9_2_b11_b12
            · exact ok_root_10_9_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_10_9_2_b11_b14
            · exact ok_root_10_9_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
            · exact ok_root_10_9_2_b11_b16
            · exact ok_root_10_9_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
            · exact ok_root_10_9_2_b11_b18
            · exact ok_root_10_9_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_10_9_2_b11_b20
            · exact ok_root_10_9_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4624)
            · exact ok_root_10_9_2_b11_b22
            · exact ok_root_10_9_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4657)
            · exact ok_root_10_9_2_b11_b24
            · exact ok_root_10_9_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
            · exact ok_root_10_9_2_b11_b26
            · exact ok_root_10_9_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4746)
            · exact ok_root_10_9_2_b11_b28
            · exact ok_root_10_9_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_10_9_2_b11_b30
            · exact ok_root_10_9_2_b11_b31

private theorem ok_root_10_9_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.l T2_6.r T3_10.r T4_9.l T5_2.l suffix4822 = some suffix4831 := by decide +kernel

private theorem ok_root_10_9_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.l T2_6.r T3_10.r T4_9.l T5_2.r suffix4831 = some suffix4863 := by decide +kernel

private theorem ok_root_10_9_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.l T2_6.r T3_10.r T4_9.r T5_2.l suffix4863 = some suffix4870 := by decide +kernel

private theorem ok_root_10_9_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.l T2_6.r T3_10.r T4_9.r T5_2.r suffix4870 = some suffix4925 := by decide +kernel

private theorem ok_root_10_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_10.l T4_9.l T5_2.l suffix4925 = some suffix4930 := by decide +kernel

private theorem ok_root_10_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_10.l T4_9.l T5_2.r suffix4930 = some suffix4931 := by decide +kernel

private theorem ok_root_10_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_10.l T4_9.r T5_2.l suffix4931 = some suffix4932 := by decide +kernel

private theorem ok_root_10_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_10.l T4_9.r T5_2.r suffix4932 = some suffix4933 := by decide +kernel

private theorem ok_root_10_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_6.l T3_10.r T4_9.l T5_2.l suffix4933 = some suffix4934 := by decide +kernel

private theorem ok_root_10_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_6.l T3_10.r T4_9.l T5_2.r suffix4934 = some suffix4935 := by decide +kernel

private theorem ok_root_10_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_6.l T3_10.r T4_9.r T5_2.l suffix4935 = some suffix4935 := by decide +kernel

private theorem ok_root_10_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.l.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_6.l T3_10.r T4_9.r T5_2.r suffix4935 = some suffix4936 := by decide +kernel

private theorem ok_root_10_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_10.l T4_9.l T5_2.l suffix4936 = some suffix5081 := by decide +kernel

private theorem ok_root_10_9_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.l suffix5082 = some suffix5083 := by decide +kernel

private theorem ok_root_10_9_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.r suffix5083 = some suffix5084 := by decide +kernel

private theorem ok_root_10_9_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.l suffix5084 = some suffix5099 := by decide +kernel

private theorem ok_root_10_9_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.r suffix5099 = some suffix5100 := by decide +kernel

private theorem ok_root_10_9_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.l suffix5100 = some suffix5101 := by decide +kernel

private theorem ok_root_10_9_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.r suffix5101 = some suffix5102 := by decide +kernel

private theorem ok_root_10_9_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.l suffix5102 = some suffix5103 := by decide +kernel

private theorem ok_root_10_9_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.r suffix5103 = some suffix5104 := by decide +kernel

private theorem ok_root_10_9_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.l suffix5104 = some suffix5137 := by decide +kernel

private theorem ok_root_10_9_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.r suffix5137 = some suffix5138 := by decide +kernel

private theorem ok_root_10_9_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.l suffix5138 = some suffix5171 := by decide +kernel

private theorem ok_root_10_9_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.r suffix5171 = some suffix5172 := by decide +kernel

private theorem ok_root_10_9_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.l suffix5172 = some suffix5205 := by decide +kernel

private theorem ok_root_10_9_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.r suffix5205 = some suffix5227 := by decide +kernel

private theorem ok_root_10_9_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.l suffix5227 = some suffix5260 := by decide +kernel

private theorem ok_root_10_9_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.l T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.r suffix5260 = some suffix5293 := by decide +kernel

private theorem ok_root_10_9_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.l suffix5293 = some suffix5294 := by decide +kernel

private theorem ok_root_10_9_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.l T3_10.l.l T4_9.l.l T5_2.r.r suffix5294 = some suffix5294 := by decide +kernel

private theorem ok_root_10_9_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.l suffix5294 = some suffix5295 := by decide +kernel

private theorem ok_root_10_9_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.l T3_10.l.l T4_9.l.r T5_2.r.r suffix5295 = some suffix5296 := by decide +kernel

private theorem ok_root_10_9_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.l suffix5296 = some suffix5297 := by decide +kernel

private theorem ok_root_10_9_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.l T3_10.l.r T4_9.l.l T5_2.r.r suffix5297 = some suffix5298 := by decide +kernel

private theorem ok_root_10_9_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.l suffix5298 = some suffix5299 := by decide +kernel

private theorem ok_root_10_9_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.l.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.l T3_10.l.r T4_9.l.r T5_2.r.r suffix5299 = some suffix5300 := by decide +kernel

private theorem ok_root_10_9_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.l suffix5300 = some suffix5301 := by decide +kernel

private theorem ok_root_10_9_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.r T3_10.l.l T4_9.l.l T5_2.r.r suffix5301 = some suffix5302 := by decide +kernel

private theorem ok_root_10_9_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.l suffix5302 = some suffix5317 := by decide +kernel

private theorem ok_root_10_9_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.l.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.r T3_10.l.l T4_9.l.r T5_2.r.r suffix5317 = some suffix5318 := by decide +kernel

private theorem ok_root_10_9_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.l suffix5318 = some suffix5319 := by decide +kernel

private theorem ok_root_10_9_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.l.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.r T3_10.l.r T4_9.l.l T5_2.r.r suffix5319 = some suffix5320 := by decide +kernel

private theorem ok_root_10_9_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.l.v) T1_0.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.l suffix5320 = some suffix5349 := by decide +kernel

private theorem ok_root_10_9_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_6.r.r.v).add T3_10.l.r.v).add T4_9.l.r.v).add T5_2.r.r.v) T1_0.r.r T2_6.r.r T3_10.l.r T4_9.l.r T5_2.r.r suffix5349 = some suffix5378 := by decide +kernel

private theorem ok_root_10_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.l.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_10.l T4_9.l T5_2.r suffix5081 = some suffix5378 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_6.r T3_10.l T4_9.l T5_2.r suffix5082 = some suffix5378
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5083)
            · exact ok_root_10_9_2_b25_b0
            · exact ok_root_10_9_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5099)
            · exact ok_root_10_9_2_b25_b2
            · exact ok_root_10_9_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
            · exact ok_root_10_9_2_b25_b4
            · exact ok_root_10_9_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5103)
            · exact ok_root_10_9_2_b25_b6
            · exact ok_root_10_9_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
            · exact ok_root_10_9_2_b25_b8
            · exact ok_root_10_9_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_10_9_2_b25_b10
            · exact ok_root_10_9_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5205)
            · exact ok_root_10_9_2_b25_b12
            · exact ok_root_10_9_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_10_9_2_b25_b14
            · exact ok_root_10_9_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5294)
            · exact ok_root_10_9_2_b25_b16
            · exact ok_root_10_9_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5295)
            · exact ok_root_10_9_2_b25_b18
            · exact ok_root_10_9_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5297)
            · exact ok_root_10_9_2_b25_b20
            · exact ok_root_10_9_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5299)
            · exact ok_root_10_9_2_b25_b22
            · exact ok_root_10_9_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_10_9_2_b25_b24
            · exact ok_root_10_9_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
            · exact ok_root_10_9_2_b25_b26
            · exact ok_root_10_9_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_10_9_2_b25_b28
            · exact ok_root_10_9_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
            · exact ok_root_10_9_2_b25_b30
            · exact ok_root_10_9_2_b25_b31

private theorem ok_root_10_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_10.l T4_9.r T5_2.l suffix5378 = some suffix5424 := by decide +kernel

private theorem ok_root_10_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.l.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_10.l T4_9.r T5_2.r suffix5424 = some suffix5670 := by decide +kernel

private theorem ok_root_10_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.l.v) T1_0.r T2_6.r T3_10.r T4_9.l T5_2.l suffix5670 = some suffix5677 := by decide +kernel

private theorem ok_root_10_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.r.v).add T4_9.l.v).add T5_2.r.v) T1_0.r T2_6.r T3_10.r T4_9.l T5_2.r suffix5677 = some suffix5762 := by decide +kernel

private theorem ok_root_10_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.l.v) T1_0.r T2_6.r T3_10.r T4_9.r T5_2.l suffix5762 = some suffix5767 := by decide +kernel

private theorem ok_root_10_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_6.r.v).add T3_10.r.v).add T4_9.r.v).add T5_2.r.v) T1_0.r T2_6.r T3_10.r T4_9.r T5_2.r suffix5767 = some suffix5880 := by decide +kernel

private theorem ok_root_10_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_6.v).add T3_10.v).add T4_9.v).add T5_2.v) T1_0 T2_6 T3_10 T4_9 T5_2 suffix3716 = some suffix5880 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_6 T3_10 T4_9 T5_2 suffix3717 = some suffix5880
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3733)
            · exact ok_root_10_9_2_b0
            · exact ok_root_10_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3741)
            · exact ok_root_10_9_2_b2
            · exact ok_root_10_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3743)
            · exact ok_root_10_9_2_b4
            · exact ok_root_10_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_10_9_2_b6
            · exact ok_root_10_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
            · exact ok_root_10_9_2_b8
            · exact ok_root_10_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
            · exact ok_root_10_9_2_b10
            · exact ok_root_10_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4831)
            · exact ok_root_10_9_2_b12
            · exact ok_root_10_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4870)
            · exact ok_root_10_9_2_b14
            · exact ok_root_10_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
            · exact ok_root_10_9_2_b16
            · exact ok_root_10_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
            · exact ok_root_10_9_2_b18
            · exact ok_root_10_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_10_9_2_b20
            · exact ok_root_10_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
            · exact ok_root_10_9_2_b22
            · exact ok_root_10_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_10_9_2_b24
            · exact ok_root_10_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
            · exact ok_root_10_9_2_b26
            · exact ok_root_10_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_10_9_2_b28
            · exact ok_root_10_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5767)
            · exact ok_root_10_9_2_b30
            · exact ok_root_10_9_2_b31

private theorem ok_root_10_9_3 : run_root_10_9 T5_3 suffix5880 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_5 : run_root_10_9 T5_5 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix5924 = some suffix5924 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix3708 = some suffix5924 := by
  have h12 : allH [] run_root_10_9 suffix5924 = some suffix5924 := rfl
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

private theorem ok_root_10_10 : run_root_10 T4_10 suffix5924 = some suffix5951 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix5951 = some suffix5952 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix3610 = some suffix5952 := by
  have h12 : allH [] run_root_10 suffix5952 = some suffix5952 := rfl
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

private theorem ok_root_11 : run_root T3_11 suffix5952 = some suffix5971 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_0.v).add T2_6.v) T1_0 T2_6 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_6 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_06

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_0_6 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_0 T2_6 L3 L4 L5 hs_0_6 = true := by
  rw [Replay00_06.original]
  exact Replay00_06.checked
#print axioms sub2_0_6
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_0_6 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
