import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_2.v).add v.v) T1_2 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix121 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix121 = some suffix250 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix250 = some suffix260 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix260 = some suffix261 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix261 = some suffix263 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix263 = some suffix309 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add v.v) T1_2 T2_2 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix309 = some suffix309 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix309 = some suffix311 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix311 = some suffix316 := by decide +kernel

private noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_3.v).add v.v) T1_2 T2_2 T3_7 T4_3 v

private theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix316 = some suffix316 := by decide +kernel

private theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix316 = some suffix316 := by decide +kernel

private theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix316 = some suffix317 := by decide +kernel

private theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix317 = some suffix321 := by decide +kernel

private theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix321 = some suffix483 := by decide +kernel

private theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix483 = some suffix586 := by decide +kernel

private theorem ok_root_7_3_6 : run_root_7_3 T5_6 suffix586 = some suffix587 := by decide +kernel

private theorem ok_root_7_3_7 : run_root_7_3 T5_7 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_3_8 : run_root_7_3 T5_8 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_3_9 : run_root_7_3 T5_9 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_3_10 : run_root_7_3 T5_10 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_3_11 : run_root_7_3 T5_11 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix316 = some suffix587 := by
  have h12 : allH [] run_root_7_3 suffix587 = some suffix587 := rfl
  have h11 := prepend (f := run_root_7_3) ok_root_7_3_11 h12
  have h10 := prepend (f := run_root_7_3) ok_root_7_3_10 h11
  have h9 := prepend (f := run_root_7_3) ok_root_7_3_9 h10
  have h8 := prepend (f := run_root_7_3) ok_root_7_3_8 h9
  have h7 := prepend (f := run_root_7_3) ok_root_7_3_7 h8
  have h6 := prepend (f := run_root_7_3) ok_root_7_3_6 h7
  have h5 := prepend (f := run_root_7_3) ok_root_7_3_5 h6
  have h4 := prepend (f := run_root_7_3) ok_root_7_3_4 h5
  have h3 := prepend (f := run_root_7_3) ok_root_7_3_3 h4
  have h2 := prepend (f := run_root_7_3) ok_root_7_3_2 h3
  have h1 := prepend (f := run_root_7_3) ok_root_7_3_1 h2
  have h0 := prepend (f := run_root_7_3) ok_root_7_3_0 h1
  exact h0

private noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add v.v) T1_2 T2_2 T3_7 T4_4 v

private theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix587 = some suffix587 := by decide +kernel

private theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix587 = some suffix590 := by decide +kernel

private theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.l suffix591 = some suffix592 := by decide +kernel

private theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_4.r suffix592 = some suffix713 := by decide +kernel

private theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.l suffix713 = some suffix714 := by decide +kernel

private theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_4.r suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.l suffix715 = some suffix716 := by decide +kernel

private theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_4.r suffix716 = some suffix851 := by decide +kernel

private theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.l suffix851 = some suffix851 := by decide +kernel

private theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_4.r suffix851 = some suffix858 := by decide +kernel

private theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.l suffix858 = some suffix859 := by decide +kernel

private theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_4.r suffix859 = some suffix868 := by decide +kernel

private theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.l suffix868 = some suffix868 := by decide +kernel

private theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_4.r suffix868 = some suffix869 := by decide +kernel

private theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.l suffix869 = some suffix870 := by decide +kernel

private theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_4.r suffix870 = some suffix876 := by decide +kernel

private theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.l suffix876 = some suffix876 := by decide +kernel

private theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_4.r suffix876 = some suffix877 := by decide +kernel

private theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.l suffix877 = some suffix894 := by decide +kernel

private theorem ok_root_7_4_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l suffix895 = some suffix896 := by decide +kernel

private theorem ok_root_7_4_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r suffix896 = some suffix897 := by decide +kernel

private theorem ok_root_7_4_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l suffix897 = some suffix898 := by decide +kernel

private theorem ok_root_7_4_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r suffix898 = some suffix899 := by decide +kernel

private theorem ok_root_7_4_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l suffix899 = some suffix900 := by decide +kernel

private theorem ok_root_7_4_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r suffix900 = some suffix933 := by decide +kernel

private theorem ok_root_7_4_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l suffix933 = some suffix966 := by decide +kernel

private theorem ok_root_7_4_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r suffix966 = some suffix999 := by decide +kernel

private theorem ok_root_7_4_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l suffix999 = some suffix1000 := by decide +kernel

private theorem ok_root_7_4_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r suffix1000 = some suffix1001 := by decide +kernel

private theorem ok_root_7_4_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l suffix1001 = some suffix1002 := by decide +kernel

private theorem ok_root_7_4_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_7_4_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l suffix1003 = some suffix1036 := by decide +kernel

private theorem ok_root_7_4_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r suffix1036 = some suffix1069 := by decide +kernel

private theorem ok_root_7_4_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l suffix1069 = some suffix1070 := by decide +kernel

private theorem ok_root_7_4_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r suffix1070 = some suffix1103 := by decide +kernel

private theorem ok_root_7_4_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.l suffix1103 = some suffix1104 := by decide +kernel

private theorem ok_root_7_4_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_4.r.r suffix1104 = some suffix1105 := by decide +kernel

private theorem ok_root_7_4_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.l suffix1105 = some suffix1106 := by decide +kernel

private theorem ok_root_7_4_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_4.r.r suffix1106 = some suffix1107 := by decide +kernel

private theorem ok_root_7_4_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.l suffix1107 = some suffix1108 := by decide +kernel

private theorem ok_root_7_4_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_4.r.r suffix1108 = some suffix1141 := by decide +kernel

private theorem ok_root_7_4_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.l suffix1141 = some suffix1173 := by decide +kernel

private theorem ok_root_7_4_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_4.r.r suffix1173 = some suffix1206 := by decide +kernel

private theorem ok_root_7_4_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.l suffix1206 = some suffix1207 := by decide +kernel

private theorem ok_root_7_4_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_4.r.r suffix1207 = some suffix1208 := by decide +kernel

private theorem ok_root_7_4_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.l suffix1208 = some suffix1209 := by decide +kernel

private theorem ok_root_7_4_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_4.r.r suffix1209 = some suffix1210 := by decide +kernel

private theorem ok_root_7_4_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.l suffix1210 = some suffix1211 := by decide +kernel

private theorem ok_root_7_4_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_4.r.r suffix1211 = some suffix1244 := by decide +kernel

private theorem ok_root_7_4_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.l suffix1244 = some suffix1277 := by decide +kernel

private theorem ok_root_7_4_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_4.r.r suffix1277 = some suffix1310 := by decide +kernel

private theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.r suffix894 = some suffix1310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.l T5_4.r suffix895 = some suffix1310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
            · exact ok_root_7_4_4_b17_b0
            · exact ok_root_7_4_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
            · exact ok_root_7_4_4_b17_b2
            · exact ok_root_7_4_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_4_4_b17_b4
            · exact ok_root_7_4_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
            · exact ok_root_7_4_4_b17_b6
            · exact ok_root_7_4_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_7_4_4_b17_b8
            · exact ok_root_7_4_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_7_4_4_b17_b10
            · exact ok_root_7_4_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_7_4_4_b17_b12
            · exact ok_root_7_4_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_7_4_4_b17_b14
            · exact ok_root_7_4_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
            · exact ok_root_7_4_4_b17_b16
            · exact ok_root_7_4_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_7_4_4_b17_b18
            · exact ok_root_7_4_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_7_4_4_b17_b20
            · exact ok_root_7_4_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1173)
            · exact ok_root_7_4_4_b17_b22
            · exact ok_root_7_4_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_7_4_4_b17_b24
            · exact ok_root_7_4_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
            · exact ok_root_7_4_4_b17_b26
            · exact ok_root_7_4_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_7_4_4_b17_b28
            · exact ok_root_7_4_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_7_4_4_b17_b30
            · exact ok_root_7_4_4_b17_b31

private theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.l suffix1310 = some suffix1311 := by decide +kernel

private theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_4.r suffix1311 = some suffix1486 := by decide +kernel

private theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.l suffix1486 = some suffix1487 := by decide +kernel

private theorem ok_root_7_4_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l suffix1488 = some suffix1489 := by decide +kernel

private theorem ok_root_7_4_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r suffix1489 = some suffix1522 := by decide +kernel

private theorem ok_root_7_4_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l suffix1522 = some suffix1545 := by decide +kernel

private theorem ok_root_7_4_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r suffix1545 = some suffix1578 := by decide +kernel

private theorem ok_root_7_4_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l suffix1578 = some suffix1579 := by decide +kernel

private theorem ok_root_7_4_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r suffix1579 = some suffix1598 := by decide +kernel

private theorem ok_root_7_4_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_7_4_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r suffix1599 = some suffix1623 := by decide +kernel

private theorem ok_root_7_4_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_7_4_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r suffix1624 = some suffix1657 := by decide +kernel

private theorem ok_root_7_4_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_7_4_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r suffix1658 = some suffix1691 := by decide +kernel

private theorem ok_root_7_4_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l suffix1691 = some suffix1692 := by decide +kernel

private theorem ok_root_7_4_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r suffix1692 = some suffix1703 := by decide +kernel

private theorem ok_root_7_4_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_7_4_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r suffix1704 = some suffix1727 := by decide +kernel

private theorem ok_root_7_4_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.l suffix1727 = some suffix1728 := by decide +kernel

private theorem ok_root_7_4_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_4.r.r suffix1728 = some suffix1753 := by decide +kernel

private theorem ok_root_7_4_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.l suffix1753 = some suffix1771 := by decide +kernel

private theorem ok_root_7_4_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_4.r.r suffix1771 = some suffix1804 := by decide +kernel

private theorem ok_root_7_4_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.l suffix1804 = some suffix1804 := by decide +kernel

private theorem ok_root_7_4_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_4.r.r suffix1804 = some suffix1805 := by decide +kernel

private theorem ok_root_7_4_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.l suffix1805 = some suffix1806 := by decide +kernel

private theorem ok_root_7_4_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_4.r.r suffix1806 = some suffix1828 := by decide +kernel

private theorem ok_root_7_4_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.l suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_7_4_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_4.r.r suffix1829 = some suffix1860 := by decide +kernel

private theorem ok_root_7_4_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.l suffix1860 = some suffix1861 := by decide +kernel

private theorem ok_root_7_4_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_4.r.r suffix1861 = some suffix1894 := by decide +kernel

private theorem ok_root_7_4_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.l suffix1894 = some suffix1895 := by decide +kernel

private theorem ok_root_7_4_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_4.r.r suffix1895 = some suffix1896 := by decide +kernel

private theorem ok_root_7_4_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.l suffix1896 = some suffix1897 := by decide +kernel

private theorem ok_root_7_4_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_4.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_4.r.r suffix1897 = some suffix1922 := by decide +kernel

private theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.r suffix1487 = some suffix1922 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.l T5_4.r suffix1488 = some suffix1922
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_7_4_4_b21_b0
            · exact ok_root_7_4_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
            · exact ok_root_7_4_4_b21_b2
            · exact ok_root_7_4_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
            · exact ok_root_7_4_4_b21_b4
            · exact ok_root_7_4_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_7_4_4_b21_b6
            · exact ok_root_7_4_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_7_4_4_b21_b8
            · exact ok_root_7_4_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
            · exact ok_root_7_4_4_b21_b10
            · exact ok_root_7_4_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
            · exact ok_root_7_4_4_b21_b12
            · exact ok_root_7_4_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_7_4_4_b21_b14
            · exact ok_root_7_4_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_7_4_4_b21_b16
            · exact ok_root_7_4_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_7_4_4_b21_b18
            · exact ok_root_7_4_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_7_4_4_b21_b20
            · exact ok_root_7_4_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_7_4_4_b21_b22
            · exact ok_root_7_4_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
            · exact ok_root_7_4_4_b21_b24
            · exact ok_root_7_4_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_7_4_4_b21_b26
            · exact ok_root_7_4_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_7_4_4_b21_b28
            · exact ok_root_7_4_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1897)
            · exact ok_root_7_4_4_b21_b30
            · exact ok_root_7_4_4_b21_b31

private theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.l suffix1922 = some suffix1923 := by decide +kernel

private theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_4.r suffix1923 = some suffix2163 := by decide +kernel

private theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.l suffix2163 = some suffix2164 := by decide +kernel

private theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_4.r suffix2164 = some suffix2245 := by decide +kernel

private theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.l suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_4.r suffix2246 = some suffix2295 := by decide +kernel

private theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.l suffix2295 = some suffix2296 := by decide +kernel

private theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_4.r suffix2296 = some suffix2382 := by decide +kernel

private theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.l suffix2382 = some suffix2383 := by decide +kernel

private theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_4.r suffix2383 = some suffix2429 := by decide +kernel

private theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_2 T2_2 T3_7 T4_4 T5_4 suffix590 = some suffix2429 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_7 T4_4 T5_4 suffix591 = some suffix2429
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

private theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.l suffix2430 = some suffix2567 := by decide +kernel

private theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.l T5_5.r suffix2567 = some suffix2570 := by decide +kernel

private theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.l suffix2570 = some suffix2577 := by decide +kernel

private theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.l T4_4.r T5_5.r suffix2577 = some suffix2578 := by decide +kernel

private theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.l suffix2578 = some suffix2811 := by decide +kernel

private theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.l T5_5.r suffix2811 = some suffix2818 := by decide +kernel

private theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.l suffix2818 = some suffix2827 := by decide +kernel

private theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.l T3_7.r T4_4.r T5_5.r suffix2827 = some suffix2828 := by decide +kernel

private theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.l suffix2828 = some suffix2831 := by decide +kernel

private theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.l T5_5.r suffix2831 = some suffix2831 := by decide +kernel

private theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.l suffix2831 = some suffix2832 := by decide +kernel

private theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.l T4_4.r T5_5.r suffix2832 = some suffix2832 := by decide +kernel

private theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.l suffix2832 = some suffix2838 := by decide +kernel

private theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.l T5_5.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.l suffix2839 = some suffix2844 := by decide +kernel

private theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_2.r T3_7.r T4_4.r T5_5.r suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_7_4_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l suffix2846 = some suffix2847 := by decide +kernel

private theorem ok_root_7_4_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_7_4_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l suffix2848 = some suffix2849 := by decide +kernel

private theorem ok_root_7_4_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r suffix2849 = some suffix2850 := by decide +kernel

private theorem ok_root_7_4_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l suffix2850 = some suffix2883 := by decide +kernel

private theorem ok_root_7_4_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r suffix2883 = some suffix2913 := by decide +kernel

private theorem ok_root_7_4_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l suffix2913 = some suffix2946 := by decide +kernel

private theorem ok_root_7_4_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r suffix2946 = some suffix2979 := by decide +kernel

private theorem ok_root_7_4_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l suffix2979 = some suffix2980 := by decide +kernel

private theorem ok_root_7_4_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r suffix2980 = some suffix2981 := by decide +kernel

private theorem ok_root_7_4_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l suffix2981 = some suffix2982 := by decide +kernel

private theorem ok_root_7_4_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r suffix2982 = some suffix2983 := by decide +kernel

private theorem ok_root_7_4_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l suffix2983 = some suffix3015 := by decide +kernel

private theorem ok_root_7_4_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r suffix3015 = some suffix3032 := by decide +kernel

private theorem ok_root_7_4_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l suffix3032 = some suffix3065 := by decide +kernel

private theorem ok_root_7_4_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r suffix3065 = some suffix3095 := by decide +kernel

private theorem ok_root_7_4_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.l suffix3095 = some suffix3096 := by decide +kernel

private theorem ok_root_7_4_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.l T5_5.l.r suffix3096 = some suffix3097 := by decide +kernel

private theorem ok_root_7_4_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.l suffix3097 = some suffix3098 := by decide +kernel

private theorem ok_root_7_4_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.l.r T5_5.l.r suffix3098 = some suffix3099 := by decide +kernel

private theorem ok_root_7_4_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.l suffix3099 = some suffix3132 := by decide +kernel

private theorem ok_root_7_4_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.l T5_5.l.r suffix3132 = some suffix3165 := by decide +kernel

private theorem ok_root_7_4_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.l suffix3165 = some suffix3198 := by decide +kernel

private theorem ok_root_7_4_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.l.r T5_5.l.r suffix3198 = some suffix3231 := by decide +kernel

private theorem ok_root_7_4_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.l suffix3231 = some suffix3232 := by decide +kernel

private theorem ok_root_7_4_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.l T5_5.l.r suffix3232 = some suffix3233 := by decide +kernel

private theorem ok_root_7_4_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.l suffix3233 = some suffix3234 := by decide +kernel

private theorem ok_root_7_4_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.l.r T5_5.l.r suffix3234 = some suffix3235 := by decide +kernel

private theorem ok_root_7_4_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.l suffix3235 = some suffix3268 := by decide +kernel

private theorem ok_root_7_4_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.l T5_5.l.r suffix3268 = some suffix3294 := by decide +kernel

private theorem ok_root_7_4_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.l suffix3294 = some suffix3327 := by decide +kernel

private theorem ok_root_7_4_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.l.r T5_5.l.r suffix3327 = some suffix3360 := by decide +kernel

private theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.l suffix2845 = some suffix3360 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.l suffix2846 = some suffix3360
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_7_4_5_b16_b0
            · exact ok_root_7_4_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2849)
            · exact ok_root_7_4_5_b16_b2
            · exact ok_root_7_4_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2883)
            · exact ok_root_7_4_5_b16_b4
            · exact ok_root_7_4_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_7_4_5_b16_b6
            · exact ok_root_7_4_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_7_4_5_b16_b8
            · exact ok_root_7_4_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_7_4_5_b16_b10
            · exact ok_root_7_4_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
            · exact ok_root_7_4_5_b16_b12
            · exact ok_root_7_4_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_7_4_5_b16_b14
            · exact ok_root_7_4_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3096)
            · exact ok_root_7_4_5_b16_b16
            · exact ok_root_7_4_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
            · exact ok_root_7_4_5_b16_b18
            · exact ok_root_7_4_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_7_4_5_b16_b20
            · exact ok_root_7_4_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
            · exact ok_root_7_4_5_b16_b22
            · exact ok_root_7_4_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3232)
            · exact ok_root_7_4_5_b16_b24
            · exact ok_root_7_4_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_7_4_5_b16_b26
            · exact ok_root_7_4_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
            · exact ok_root_7_4_5_b16_b28
            · exact ok_root_7_4_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3327)
            · exact ok_root_7_4_5_b16_b30
            · exact ok_root_7_4_5_b16_b31

private theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.l T4_4.l T5_5.r suffix3360 = some suffix3489 := by decide +kernel

private theorem ok_root_7_4_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix3490 = some suffix3491 := by decide +kernel

private theorem ok_root_7_4_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix3491 = some suffix3492 := by decide +kernel

private theorem ok_root_7_4_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix3492 = some suffix3493 := by decide +kernel

private theorem ok_root_7_4_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix3493 = some suffix3493 := by decide +kernel

private theorem ok_root_7_4_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix3493 = some suffix3526 := by decide +kernel

private theorem ok_root_7_4_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix3526 = some suffix3557 := by decide +kernel

private theorem ok_root_7_4_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix3557 = some suffix3558 := by decide +kernel

private theorem ok_root_7_4_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix3558 = some suffix3559 := by decide +kernel

private theorem ok_root_7_4_5_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix3559 = some suffix3560 := by decide +kernel

private theorem ok_root_7_4_5_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix3560 = some suffix3561 := by decide +kernel

private theorem ok_root_7_4_5_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix3561 = some suffix3562 := by decide +kernel

private theorem ok_root_7_4_5_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix3562 = some suffix3562 := by decide +kernel

private theorem ok_root_7_4_5_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix3562 = some suffix3595 := by decide +kernel

private theorem ok_root_7_4_5_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix3595 = some suffix3623 := by decide +kernel

private theorem ok_root_7_4_5_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix3623 = some suffix3624 := by decide +kernel

private theorem ok_root_7_4_5_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix3624 = some suffix3625 := by decide +kernel

private theorem ok_root_7_4_5_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix3625 = some suffix3626 := by decide +kernel

private theorem ok_root_7_4_5_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix3626 = some suffix3627 := by decide +kernel

private theorem ok_root_7_4_5_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix3627 = some suffix3628 := by decide +kernel

private theorem ok_root_7_4_5_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix3628 = some suffix3629 := by decide +kernel

private theorem ok_root_7_4_5_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix3629 = some suffix3662 := by decide +kernel

private theorem ok_root_7_4_5_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix3662 = some suffix3695 := by decide +kernel

private theorem ok_root_7_4_5_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix3695 = some suffix3726 := by decide +kernel

private theorem ok_root_7_4_5_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix3726 = some suffix3756 := by decide +kernel

private theorem ok_root_7_4_5_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix3756 = some suffix3757 := by decide +kernel

private theorem ok_root_7_4_5_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix3757 = some suffix3758 := by decide +kernel

private theorem ok_root_7_4_5_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix3758 = some suffix3759 := by decide +kernel

private theorem ok_root_7_4_5_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix3759 = some suffix3760 := by decide +kernel

private theorem ok_root_7_4_5_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix3760 = some suffix3793 := by decide +kernel

private theorem ok_root_7_4_5_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix3793 = some suffix3826 := by decide +kernel

private theorem ok_root_7_4_5_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix3826 = some suffix3859 := by decide +kernel

private theorem ok_root_7_4_5_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix3859 = some suffix3890 := by decide +kernel

private theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_5.l suffix3489 = some suffix3890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.l T4_4.r T5_5.l suffix3490 = some suffix3890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3559)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3491)
            · exact ok_root_7_4_5_b18_b0
            · exact ok_root_7_4_5_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3493)
            · exact ok_root_7_4_5_b18_b2
            · exact ok_root_7_4_5_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_7_4_5_b18_b4
            · exact ok_root_7_4_5_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3558)
            · exact ok_root_7_4_5_b18_b6
            · exact ok_root_7_4_5_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3560)
            · exact ok_root_7_4_5_b18_b8
            · exact ok_root_7_4_5_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3562)
            · exact ok_root_7_4_5_b18_b10
            · exact ok_root_7_4_5_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3595)
            · exact ok_root_7_4_5_b18_b12
            · exact ok_root_7_4_5_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3624)
            · exact ok_root_7_4_5_b18_b14
            · exact ok_root_7_4_5_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_7_4_5_b18_b16
            · exact ok_root_7_4_5_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3628)
            · exact ok_root_7_4_5_b18_b18
            · exact ok_root_7_4_5_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3662)
            · exact ok_root_7_4_5_b18_b20
            · exact ok_root_7_4_5_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3726)
            · exact ok_root_7_4_5_b18_b22
            · exact ok_root_7_4_5_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3757)
            · exact ok_root_7_4_5_b18_b24
            · exact ok_root_7_4_5_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3759)
            · exact ok_root_7_4_5_b18_b26
            · exact ok_root_7_4_5_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3793)
            · exact ok_root_7_4_5_b18_b28
            · exact ok_root_7_4_5_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
            · exact ok_root_7_4_5_b18_b30
            · exact ok_root_7_4_5_b18_b31

private theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.l T4_4.r T5_5.r suffix3890 = some suffix4020 := by decide +kernel

private theorem ok_root_7_4_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.l suffix4021 = some suffix4054 := by decide +kernel

private theorem ok_root_7_4_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.r suffix4054 = some suffix4087 := by decide +kernel

private theorem ok_root_7_4_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.l suffix4087 = some suffix4120 := by decide +kernel

private theorem ok_root_7_4_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.r suffix4120 = some suffix4153 := by decide +kernel

private theorem ok_root_7_4_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.l suffix4153 = some suffix4181 := by decide +kernel

private theorem ok_root_7_4_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.r suffix4181 = some suffix4208 := by decide +kernel

private theorem ok_root_7_4_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.l suffix4208 = some suffix4241 := by decide +kernel

private theorem ok_root_7_4_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.r suffix4241 = some suffix4274 := by decide +kernel

private theorem ok_root_7_4_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.l suffix4274 = some suffix4307 := by decide +kernel

private theorem ok_root_7_4_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.r suffix4307 = some suffix4333 := by decide +kernel

private theorem ok_root_7_4_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.l suffix4333 = some suffix4366 := by decide +kernel

private theorem ok_root_7_4_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.r suffix4366 = some suffix4399 := by decide +kernel

private theorem ok_root_7_4_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.l suffix4399 = some suffix4418 := by decide +kernel

private theorem ok_root_7_4_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.r suffix4418 = some suffix4426 := by decide +kernel

private theorem ok_root_7_4_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.l suffix4426 = some suffix4459 := by decide +kernel

private theorem ok_root_7_4_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.r suffix4459 = some suffix4489 := by decide +kernel

private theorem ok_root_7_4_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.l suffix4489 = some suffix4522 := by decide +kernel

private theorem ok_root_7_4_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.l.r suffix4522 = some suffix4555 := by decide +kernel

private theorem ok_root_7_4_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.l suffix4555 = some suffix4588 := by decide +kernel

private theorem ok_root_7_4_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.l.r suffix4588 = some suffix4621 := by decide +kernel

private theorem ok_root_7_4_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.l suffix4621 = some suffix4622 := by decide +kernel

private theorem ok_root_7_4_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.l.r suffix4622 = some suffix4648 := by decide +kernel

private theorem ok_root_7_4_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.l suffix4648 = some suffix4681 := by decide +kernel

private theorem ok_root_7_4_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.l.r suffix4681 = some suffix4714 := by decide +kernel

private theorem ok_root_7_4_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.l suffix4714 = some suffix4747 := by decide +kernel

private theorem ok_root_7_4_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.l.r suffix4747 = some suffix4776 := by decide +kernel

private theorem ok_root_7_4_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.l suffix4776 = some suffix4809 := by decide +kernel

private theorem ok_root_7_4_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.l.r suffix4809 = some suffix4842 := by decide +kernel

private theorem ok_root_7_4_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.l suffix4842 = some suffix4863 := by decide +kernel

private theorem ok_root_7_4_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.l.r suffix4863 = some suffix4880 := by decide +kernel

private theorem ok_root_7_4_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.l suffix4880 = some suffix4913 := by decide +kernel

private theorem ok_root_7_4_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.l.r suffix4913 = some suffix4946 := by decide +kernel

private theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_5.l suffix4020 = some suffix4946 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.l T5_5.l suffix4021 = some suffix4946
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4489)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_7_4_5_b20_b0
            · exact ok_root_7_4_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4120)
            · exact ok_root_7_4_5_b20_b2
            · exact ok_root_7_4_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
            · exact ok_root_7_4_5_b20_b4
            · exact ok_root_7_4_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
            · exact ok_root_7_4_5_b20_b6
            · exact ok_root_7_4_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4307)
            · exact ok_root_7_4_5_b20_b8
            · exact ok_root_7_4_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4366)
            · exact ok_root_7_4_5_b20_b10
            · exact ok_root_7_4_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_7_4_5_b20_b12
            · exact ok_root_7_4_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_7_4_5_b20_b14
            · exact ok_root_7_4_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4522)
            · exact ok_root_7_4_5_b20_b16
            · exact ok_root_7_4_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4588)
            · exact ok_root_7_4_5_b20_b18
            · exact ok_root_7_4_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_7_4_5_b20_b20
            · exact ok_root_7_4_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
            · exact ok_root_7_4_5_b20_b22
            · exact ok_root_7_4_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4747)
            · exact ok_root_7_4_5_b20_b24
            · exact ok_root_7_4_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
            · exact ok_root_7_4_5_b20_b26
            · exact ok_root_7_4_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
            · exact ok_root_7_4_5_b20_b28
            · exact ok_root_7_4_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_7_4_5_b20_b30
            · exact ok_root_7_4_5_b20_b31

private theorem ok_root_7_4_5_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.r.l suffix4947 = some suffix4966 := by decide +kernel

private theorem ok_root_7_4_5_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.l T5_5.r.r suffix4966 = some suffix4967 := by decide +kernel

private theorem ok_root_7_4_5_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.r.l suffix4967 = some suffix4992 := by decide +kernel

private theorem ok_root_7_4_5_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.l.r T5_5.r.r suffix4992 = some suffix4993 := by decide +kernel

private theorem ok_root_7_4_5_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.r.l suffix4993 = some suffix5000 := by decide +kernel

private theorem ok_root_7_4_5_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.l T5_5.r.r suffix5000 = some suffix5000 := by decide +kernel

private theorem ok_root_7_4_5_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.r.l suffix5000 = some suffix5021 := by decide +kernel

private theorem ok_root_7_4_5_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.l.r T5_5.r.r suffix5021 = some suffix5022 := by decide +kernel

private theorem ok_root_7_4_5_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.r.l suffix5022 = some suffix5023 := by decide +kernel

private theorem ok_root_7_4_5_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.l T5_5.r.r suffix5023 = some suffix5023 := by decide +kernel

private theorem ok_root_7_4_5_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.r.l suffix5023 = some suffix5044 := by decide +kernel

private theorem ok_root_7_4_5_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.l.r T5_5.r.r suffix5044 = some suffix5045 := by decide +kernel

private theorem ok_root_7_4_5_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.r.l suffix5045 = some suffix5047 := by decide +kernel

private theorem ok_root_7_4_5_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.l T5_5.r.r suffix5047 = some suffix5047 := by decide +kernel

private theorem ok_root_7_4_5_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.r.l suffix5047 = some suffix5062 := by decide +kernel

private theorem ok_root_7_4_5_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.l.r T5_5.r.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_7_4_5_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.r.l suffix5063 = some suffix5088 := by decide +kernel

private theorem ok_root_7_4_5_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.l T5_5.r.r suffix5088 = some suffix5089 := by decide +kernel

private theorem ok_root_7_4_5_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.r.l suffix5089 = some suffix5122 := by decide +kernel

private theorem ok_root_7_4_5_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.l.r T5_5.r.r suffix5122 = some suffix5123 := by decide +kernel

private theorem ok_root_7_4_5_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.r.l suffix5123 = some suffix5124 := by decide +kernel

private theorem ok_root_7_4_5_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.l T5_5.r.r suffix5124 = some suffix5125 := by decide +kernel

private theorem ok_root_7_4_5_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.r.l suffix5125 = some suffix5158 := by decide +kernel

private theorem ok_root_7_4_5_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.l.r T5_5.r.r suffix5158 = some suffix5159 := by decide +kernel

private theorem ok_root_7_4_5_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.r.l suffix5159 = some suffix5172 := by decide +kernel

private theorem ok_root_7_4_5_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.l T5_5.r.r suffix5172 = some suffix5172 := by decide +kernel

private theorem ok_root_7_4_5_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.r.l suffix5172 = some suffix5205 := by decide +kernel

private theorem ok_root_7_4_5_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.l.r T5_5.r.r suffix5205 = some suffix5214 := by decide +kernel

private theorem ok_root_7_4_5_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.r.l suffix5214 = some suffix5215 := by decide +kernel

private theorem ok_root_7_4_5_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.l T5_5.r.r suffix5215 = some suffix5215 := by decide +kernel

private theorem ok_root_7_4_5_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.r.l suffix5215 = some suffix5247 := by decide +kernel

private theorem ok_root_7_4_5_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.l.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.l.r T5_5.r.r suffix5247 = some suffix5248 := by decide +kernel

private theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.r T4_4.l T5_5.r suffix4946 = some suffix5248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.l T5_5.r suffix4947 = some suffix5248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
            · exact ok_root_7_4_5_b21_b0
            · exact ok_root_7_4_5_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_7_4_5_b21_b2
            · exact ok_root_7_4_5_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5000)
            · exact ok_root_7_4_5_b21_b4
            · exact ok_root_7_4_5_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5021)
            · exact ok_root_7_4_5_b21_b6
            · exact ok_root_7_4_5_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_7_4_5_b21_b8
            · exact ok_root_7_4_5_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
            · exact ok_root_7_4_5_b21_b10
            · exact ok_root_7_4_5_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_7_4_5_b21_b12
            · exact ok_root_7_4_5_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_7_4_5_b21_b14
            · exact ok_root_7_4_5_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
            · exact ok_root_7_4_5_b21_b16
            · exact ok_root_7_4_5_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_7_4_5_b21_b18
            · exact ok_root_7_4_5_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
            · exact ok_root_7_4_5_b21_b20
            · exact ok_root_7_4_5_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
            · exact ok_root_7_4_5_b21_b22
            · exact ok_root_7_4_5_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5172)
            · exact ok_root_7_4_5_b21_b24
            · exact ok_root_7_4_5_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5205)
            · exact ok_root_7_4_5_b21_b26
            · exact ok_root_7_4_5_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
            · exact ok_root_7_4_5_b21_b28
            · exact ok_root_7_4_5_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
            · exact ok_root_7_4_5_b21_b30
            · exact ok_root_7_4_5_b21_b31

private theorem ok_root_7_4_5_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix5249 = some suffix5282 := by decide +kernel

private theorem ok_root_7_4_5_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix5282 = some suffix5315 := by decide +kernel

private theorem ok_root_7_4_5_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix5315 = some suffix5316 := by decide +kernel

private theorem ok_root_7_4_5_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix5316 = some suffix5317 := by decide +kernel

private theorem ok_root_7_4_5_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix5317 = some suffix5318 := by decide +kernel

private theorem ok_root_7_4_5_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix5318 = some suffix5346 := by decide +kernel

private theorem ok_root_7_4_5_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_7_4_5_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_7_4_5_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix5348 = some suffix5381 := by decide +kernel

private theorem ok_root_7_4_5_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix5381 = some suffix5414 := by decide +kernel

private theorem ok_root_7_4_5_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix5414 = some suffix5415 := by decide +kernel

private theorem ok_root_7_4_5_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix5415 = some suffix5416 := by decide +kernel

private theorem ok_root_7_4_5_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix5416 = some suffix5417 := by decide +kernel

private theorem ok_root_7_4_5_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix5417 = some suffix5447 := by decide +kernel

private theorem ok_root_7_4_5_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix5447 = some suffix5448 := by decide +kernel

private theorem ok_root_7_4_5_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix5448 = some suffix5449 := by decide +kernel

private theorem ok_root_7_4_5_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.l suffix5449 = some suffix5482 := by decide +kernel

private theorem ok_root_7_4_5_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.l.r suffix5482 = some suffix5515 := by decide +kernel

private theorem ok_root_7_4_5_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.l suffix5515 = some suffix5547 := by decide +kernel

private theorem ok_root_7_4_5_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.l.r suffix5547 = some suffix5580 := by decide +kernel

private theorem ok_root_7_4_5_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.l suffix5580 = some suffix5613 := by decide +kernel

private theorem ok_root_7_4_5_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.l.r suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_7_4_5_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.l suffix5646 = some suffix5647 := by decide +kernel

private theorem ok_root_7_4_5_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.l.r suffix5647 = some suffix5648 := by decide +kernel

private theorem ok_root_7_4_5_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.l suffix5648 = some suffix5681 := by decide +kernel

private theorem ok_root_7_4_5_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.l.r suffix5681 = some suffix5714 := by decide +kernel

private theorem ok_root_7_4_5_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.l suffix5714 = some suffix5747 := by decide +kernel

private theorem ok_root_7_4_5_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.l.r suffix5747 = some suffix5780 := by decide +kernel

private theorem ok_root_7_4_5_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.l suffix5780 = some suffix5813 := by decide +kernel

private theorem ok_root_7_4_5_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.l.r suffix5813 = some suffix5846 := by decide +kernel

private theorem ok_root_7_4_5_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.l suffix5846 = some suffix5847 := by decide +kernel

private theorem ok_root_7_4_5_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.l.r suffix5847 = some suffix5848 := by decide +kernel

private theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_5.l suffix5248 = some suffix5848 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.r T5_5.l suffix5249 = some suffix5848
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5282)
            · exact ok_root_7_4_5_b22_b0
            · exact ok_root_7_4_5_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
            · exact ok_root_7_4_5_b22_b2
            · exact ok_root_7_4_5_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
            · exact ok_root_7_4_5_b22_b4
            · exact ok_root_7_4_5_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_7_4_5_b22_b6
            · exact ok_root_7_4_5_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
            · exact ok_root_7_4_5_b22_b8
            · exact ok_root_7_4_5_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
            · exact ok_root_7_4_5_b22_b10
            · exact ok_root_7_4_5_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5417)
            · exact ok_root_7_4_5_b22_b12
            · exact ok_root_7_4_5_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5448)
            · exact ok_root_7_4_5_b22_b14
            · exact ok_root_7_4_5_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
            · exact ok_root_7_4_5_b22_b16
            · exact ok_root_7_4_5_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5547)
            · exact ok_root_7_4_5_b22_b18
            · exact ok_root_7_4_5_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
            · exact ok_root_7_4_5_b22_b20
            · exact ok_root_7_4_5_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
            · exact ok_root_7_4_5_b22_b22
            · exact ok_root_7_4_5_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5681)
            · exact ok_root_7_4_5_b22_b24
            · exact ok_root_7_4_5_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5747)
            · exact ok_root_7_4_5_b22_b26
            · exact ok_root_7_4_5_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
            · exact ok_root_7_4_5_b22_b28
            · exact ok_root_7_4_5_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5847)
            · exact ok_root_7_4_5_b22_b30
            · exact ok_root_7_4_5_b22_b31

private theorem ok_root_7_4_5_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix5849 = some suffix5869 := by decide +kernel

private theorem ok_root_7_4_5_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix5869 = some suffix5870 := by decide +kernel

private theorem ok_root_7_4_5_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix5870 = some suffix5871 := by decide +kernel

private theorem ok_root_7_4_5_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix5871 = some suffix5871 := by decide +kernel

private theorem ok_root_7_4_5_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix5871 = some suffix5872 := by decide +kernel

private theorem ok_root_7_4_5_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix5872 = some suffix5873 := by decide +kernel

private theorem ok_root_7_4_5_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix5873 = some suffix5874 := by decide +kernel

private theorem ok_root_7_4_5_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix5874 = some suffix5874 := by decide +kernel

private theorem ok_root_7_4_5_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix5874 = some suffix5893 := by decide +kernel

private theorem ok_root_7_4_5_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix5893 = some suffix5894 := by decide +kernel

private theorem ok_root_7_4_5_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix5894 = some suffix5895 := by decide +kernel

private theorem ok_root_7_4_5_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r suffix5895 = some suffix5895 := by decide +kernel

private theorem ok_root_7_4_5_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l suffix5895 = some suffix5896 := by decide +kernel

private theorem ok_root_7_4_5_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r suffix5896 = some suffix5897 := by decide +kernel

private theorem ok_root_7_4_5_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l suffix5897 = some suffix5898 := by decide +kernel

private theorem ok_root_7_4_5_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.l T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r suffix5898 = some suffix5898 := by decide +kernel

private theorem ok_root_7_4_5_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.l suffix5898 = some suffix5931 := by decide +kernel

private theorem ok_root_7_4_5_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.l T5_5.r.r suffix5931 = some suffix5952 := by decide +kernel

private theorem ok_root_7_4_5_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.l suffix5952 = some suffix5979 := by decide +kernel

private theorem ok_root_7_4_5_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.l T4_4.r.r T5_5.r.r suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_7_4_5_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.l suffix5980 = some suffix6012 := by decide +kernel

private theorem ok_root_7_4_5_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.l T5_5.r.r suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_7_4_5_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.l suffix6013 = some suffix6014 := by decide +kernel

private theorem ok_root_7_4_5_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.l T3_7.r.r T4_4.r.r T5_5.r.r suffix6014 = some suffix6015 := by decide +kernel

private theorem ok_root_7_4_5_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.l suffix6015 = some suffix6048 := by decide +kernel

private theorem ok_root_7_4_5_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.l T5_5.r.r suffix6048 = some suffix6065 := by decide +kernel

private theorem ok_root_7_4_5_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.l suffix6065 = some suffix6096 := by decide +kernel

private theorem ok_root_7_4_5_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.l T4_4.r.r T5_5.r.r suffix6096 = some suffix6103 := by decide +kernel

private theorem ok_root_7_4_5_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.l suffix6103 = some suffix6136 := by decide +kernel

private theorem ok_root_7_4_5_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.l T5_5.r.r suffix6136 = some suffix6155 := by decide +kernel

private theorem ok_root_7_4_5_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.l.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.l suffix6155 = some suffix6156 := by decide +kernel

private theorem ok_root_7_4_5_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.r.r.v) T1_2.r.r T2_2.l.r T3_7.r.r T4_4.r.r T5_5.r.r suffix6156 = some suffix6157 := by decide +kernel

private theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.l T3_7.r T4_4.r T5_5.r suffix5848 = some suffix6157 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_7.r T4_4.r T5_5.r suffix5849 = some suffix6157
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
            · exact ok_root_7_4_5_b23_b0
            · exact ok_root_7_4_5_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
            · exact ok_root_7_4_5_b23_b2
            · exact ok_root_7_4_5_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5872)
            · exact ok_root_7_4_5_b23_b4
            · exact ok_root_7_4_5_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5874)
            · exact ok_root_7_4_5_b23_b6
            · exact ok_root_7_4_5_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_7_4_5_b23_b8
            · exact ok_root_7_4_5_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5895)
            · exact ok_root_7_4_5_b23_b10
            · exact ok_root_7_4_5_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
            · exact ok_root_7_4_5_b23_b12
            · exact ok_root_7_4_5_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
            · exact ok_root_7_4_5_b23_b14
            · exact ok_root_7_4_5_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5931)
            · exact ok_root_7_4_5_b23_b16
            · exact ok_root_7_4_5_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_7_4_5_b23_b18
            · exact ok_root_7_4_5_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
            · exact ok_root_7_4_5_b23_b20
            · exact ok_root_7_4_5_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_7_4_5_b23_b22
            · exact ok_root_7_4_5_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6048)
            · exact ok_root_7_4_5_b23_b24
            · exact ok_root_7_4_5_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
            · exact ok_root_7_4_5_b23_b26
            · exact ok_root_7_4_5_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6136)
            · exact ok_root_7_4_5_b23_b28
            · exact ok_root_7_4_5_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_7_4_5_b23_b30
            · exact ok_root_7_4_5_b23_b31

private theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_5.l suffix6157 = some suffix6290 := by decide +kernel

private theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.l T4_4.l T5_5.r suffix6290 = some suffix6299 := by decide +kernel

private theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.l suffix6299 = some suffix6457 := by decide +kernel

private theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.r suffix6457 = some suffix6478 := by decide +kernel

private theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.l suffix6478 = some suffix6717 := by decide +kernel

private theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.r suffix6717 = some suffix6754 := by decide +kernel

private theorem ok_root_7_4_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix6755 = some suffix6784 := by decide +kernel

private theorem ok_root_7_4_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix6784 = some suffix6807 := by decide +kernel

private theorem ok_root_7_4_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix6807 = some suffix6808 := by decide +kernel

private theorem ok_root_7_4_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix6808 = some suffix6809 := by decide +kernel

private theorem ok_root_7_4_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix6809 = some suffix6810 := by decide +kernel

private theorem ok_root_7_4_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix6810 = some suffix6811 := by decide +kernel

private theorem ok_root_7_4_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix6811 = some suffix6812 := by decide +kernel

private theorem ok_root_7_4_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix6812 = some suffix6813 := by decide +kernel

private theorem ok_root_7_4_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix6813 = some suffix6814 := by decide +kernel

private theorem ok_root_7_4_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix6814 = some suffix6815 := by decide +kernel

private theorem ok_root_7_4_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix6815 = some suffix6816 := by decide +kernel

private theorem ok_root_7_4_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix6816 = some suffix6817 := by decide +kernel

private theorem ok_root_7_4_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix6817 = some suffix6818 := by decide +kernel

private theorem ok_root_7_4_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix6818 = some suffix6819 := by decide +kernel

private theorem ok_root_7_4_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix6819 = some suffix6819 := by decide +kernel

private theorem ok_root_7_4_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix6819 = some suffix6820 := by decide +kernel

private theorem ok_root_7_4_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix6820 = some suffix6853 := by decide +kernel

private theorem ok_root_7_4_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix6853 = some suffix6886 := by decide +kernel

private theorem ok_root_7_4_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix6886 = some suffix6913 := by decide +kernel

private theorem ok_root_7_4_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix6913 = some suffix6946 := by decide +kernel

private theorem ok_root_7_4_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix6946 = some suffix6978 := by decide +kernel

private theorem ok_root_7_4_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix6978 = some suffix7011 := by decide +kernel

private theorem ok_root_7_4_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_7_4_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix7012 = some suffix7013 := by decide +kernel

private theorem ok_root_7_4_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix7013 = some suffix7037 := by decide +kernel

private theorem ok_root_7_4_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix7037 = some suffix7058 := by decide +kernel

private theorem ok_root_7_4_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix7058 = some suffix7059 := by decide +kernel

private theorem ok_root_7_4_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix7059 = some suffix7060 := by decide +kernel

private theorem ok_root_7_4_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix7060 = some suffix7061 := by decide +kernel

private theorem ok_root_7_4_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix7061 = some suffix7074 := by decide +kernel

private theorem ok_root_7_4_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix7074 = some suffix7075 := by decide +kernel

private theorem ok_root_7_4_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix7075 = some suffix7076 := by decide +kernel

private theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.l suffix6754 = some suffix7076 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.l suffix6755 = some suffix7076
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
            · exact ok_root_7_4_5_b30_b0
            · exact ok_root_7_4_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
            · exact ok_root_7_4_5_b30_b2
            · exact ok_root_7_4_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
            · exact ok_root_7_4_5_b30_b4
            · exact ok_root_7_4_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6812)
            · exact ok_root_7_4_5_b30_b6
            · exact ok_root_7_4_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_7_4_5_b30_b8
            · exact ok_root_7_4_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_7_4_5_b30_b10
            · exact ok_root_7_4_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
            · exact ok_root_7_4_5_b30_b12
            · exact ok_root_7_4_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
            · exact ok_root_7_4_5_b30_b14
            · exact ok_root_7_4_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7013)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
            · exact ok_root_7_4_5_b30_b16
            · exact ok_root_7_4_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
            · exact ok_root_7_4_5_b30_b18
            · exact ok_root_7_4_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_7_4_5_b30_b20
            · exact ok_root_7_4_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_7_4_5_b30_b22
            · exact ok_root_7_4_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7037)
            · exact ok_root_7_4_5_b30_b24
            · exact ok_root_7_4_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7059)
            · exact ok_root_7_4_5_b30_b26
            · exact ok_root_7_4_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_7_4_5_b30_b28
            · exact ok_root_7_4_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_7_4_5_b30_b30
            · exact ok_root_7_4_5_b30_b31

private theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.r suffix7076 = some suffix7192 := by decide +kernel

private theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_2 T2_2 T3_7 T4_4 T5_5 suffix2429 = some suffix7192 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_7 T4_4 T5_5 suffix2430 = some suffix7192
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5848)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6290)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7076)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

private theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix7192 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix7201 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix7201 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix7201 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix7201 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix7201 = some suffix7201 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix587 = some suffix7201 := by
  have h12 : allH [] run_root_7_4 suffix7201 = some suffix7201 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

private theorem ok_root_7_5 : run_root_7 T4_5 suffix7201 = some suffix7252 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix7252 = some suffix7254 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix7254 = some suffix7255 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix7255 = some suffix7257 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix7257 = some suffix7260 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix7260 = some suffix7261 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix7261 = some suffix7261 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix309 = some suffix7261 := by
  have h12 : allH [] run_root_7 suffix7261 = some suffix7261 := rfl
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

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_8.v).add v.v) T1_2 T2_2 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix7261 = some suffix7262 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix7262 = some suffix7263 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix7263 = some suffix7263 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix7263 = some suffix7272 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix7272 = some suffix7383 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix7383 = some suffix7390 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix7390 = some suffix7390 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix7390 = some suffix7390 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix7390 = some suffix7391 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix7391 = some suffix7429 := by decide +kernel

private noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_8.v).add T4_10.v).add v.v) T1_2 T2_2 T3_8 T4_10 v

private theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix7429 = some suffix7429 := by decide +kernel

private theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix7429 = some suffix7429 := by decide +kernel

private theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix7429 = some suffix7434 := by decide +kernel

private theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.l suffix7435 = some suffix7436 := by decide +kernel

private theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.r suffix7436 = some suffix7437 := by decide +kernel

private theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.l suffix7437 = some suffix7437 := by decide +kernel

private theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.r suffix7437 = some suffix7437 := by decide +kernel

private theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.l suffix7437 = some suffix7452 := by decide +kernel

private theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.r suffix7452 = some suffix7466 := by decide +kernel

private theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.l suffix7466 = some suffix7467 := by decide +kernel

private theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.r suffix7467 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.l T4_10.l T5_3.l suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.r T3_8.l T4_10.l T5_3.r suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.l T4_10.r T5_3.l suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.r T3_8.l T4_10.r T5_3.r suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.r T4_10.l T5_3.l suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.r T3_8.r T4_10.l T5_3.r suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.r T4_10.r T5_3.l suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.r T3_8.r T4_10.r T5_3.r suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_8_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.l T3_8.l T4_10.l T5_3.l suffix7469 = some suffix7470 := by decide +kernel

private theorem ok_root_8_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.l T3_8.l T4_10.l T5_3.r suffix7470 = some suffix7471 := by decide +kernel

private theorem ok_root_8_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.l T3_8.l T4_10.r T5_3.l suffix7471 = some suffix7472 := by decide +kernel

private theorem ok_root_8_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.l T3_8.l T4_10.r T5_3.r suffix7472 = some suffix7472 := by decide +kernel

private theorem ok_root_8_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.l T3_8.r T4_10.l T5_3.l suffix7472 = some suffix7616 := by decide +kernel

private theorem ok_root_8_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.l T3_8.r T4_10.l T5_3.r suffix7616 = some suffix7745 := by decide +kernel

private theorem ok_root_8_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.l T3_8.r T4_10.r T5_3.l suffix7745 = some suffix7781 := by decide +kernel

private theorem ok_root_8_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.l T3_8.r T4_10.r T5_3.r suffix7781 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.r T3_8.l T4_10.l T5_3.l suffix7826 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.r T3_8.l T4_10.l T5_3.r suffix7826 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.r T3_8.l T4_10.r T5_3.l suffix7826 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.r T3_8.l T4_10.r T5_3.r suffix7826 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.r T3_8.r T4_10.l T5_3.l suffix7826 = some suffix7826 := by decide +kernel

private theorem ok_root_8_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.r T3_8.r T4_10.l T5_3.r suffix7826 = some suffix7827 := by decide +kernel

private theorem ok_root_8_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.r T3_8.r T4_10.r T5_3.l suffix7827 = some suffix7827 := by decide +kernel

private theorem ok_root_8_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.r T3_8.r T4_10.r T5_3.r suffix7827 = some suffix7827 := by decide +kernel

private theorem ok_root_8_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_8.v).add T4_10.v).add T5_3.v) T1_2 T2_2 T3_8 T4_10 T5_3 suffix7434 = some suffix7827 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_8 T4_10 T5_3 suffix7435 = some suffix7827
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
            · exact ok_root_8_10_3_b0
            · exact ok_root_8_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7437)
            · exact ok_root_8_10_3_b2
            · exact ok_root_8_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7452)
            · exact ok_root_8_10_3_b4
            · exact ok_root_8_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7467)
            · exact ok_root_8_10_3_b6
            · exact ok_root_8_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_10_3_b8
            · exact ok_root_8_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_10_3_b10
            · exact ok_root_8_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_10_3_b12
            · exact ok_root_8_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_8_10_3_b14
            · exact ok_root_8_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7470)
            · exact ok_root_8_10_3_b16
            · exact ok_root_8_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
            · exact ok_root_8_10_3_b18
            · exact ok_root_8_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7616)
            · exact ok_root_8_10_3_b20
            · exact ok_root_8_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_8_10_3_b22
            · exact ok_root_8_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
            · exact ok_root_8_10_3_b24
            · exact ok_root_8_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
            · exact ok_root_8_10_3_b26
            · exact ok_root_8_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
            · exact ok_root_8_10_3_b28
            · exact ok_root_8_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7827)
            · exact ok_root_8_10_3_b30
            · exact ok_root_8_10_3_b31

private theorem ok_root_8_10_4 : run_root_8_10 T5_4 suffix7827 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_5 : run_root_8_10 T5_5 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_6 : run_root_8_10 T5_6 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_7 : run_root_8_10 T5_7 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_8 : run_root_8_10 T5_8 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_9 : run_root_8_10 T5_9 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_10 : run_root_8_10 T5_10 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10_11 : run_root_8_10 T5_11 suffix7831 = some suffix7831 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix7429 = some suffix7831 := by
  have h12 : allH [] run_root_8_10 suffix7831 = some suffix7831 := rfl
  have h11 := prepend (f := run_root_8_10) ok_root_8_10_11 h12
  have h10 := prepend (f := run_root_8_10) ok_root_8_10_10 h11
  have h9 := prepend (f := run_root_8_10) ok_root_8_10_9 h10
  have h8 := prepend (f := run_root_8_10) ok_root_8_10_8 h9
  have h7 := prepend (f := run_root_8_10) ok_root_8_10_7 h8
  have h6 := prepend (f := run_root_8_10) ok_root_8_10_6 h7
  have h5 := prepend (f := run_root_8_10) ok_root_8_10_5 h6
  have h4 := prepend (f := run_root_8_10) ok_root_8_10_4 h5
  have h3 := prepend (f := run_root_8_10) ok_root_8_10_3 h4
  have h2 := prepend (f := run_root_8_10) ok_root_8_10_2 h3
  have h1 := prepend (f := run_root_8_10) ok_root_8_10_1 h2
  have h0 := prepend (f := run_root_8_10) ok_root_8_10_0 h1
  exact h0

private theorem ok_root_8_11 : run_root_8 T4_11 suffix7831 = some suffix7833 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix7261 = some suffix7833 := by
  have h12 : allH [] run_root_8 suffix7833 = some suffix7833 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_9.v).add v.v) T1_2 T2_2 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix7833 = some suffix7835 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix7835 = some suffix7837 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix7837 = some suffix7838 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix7838 = some suffix7838 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix7838 = some suffix7841 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix7841 = some suffix7842 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix7842 = some suffix7842 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix7842 = some suffix7842 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix7842 = some suffix7842 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix7842 = some suffix7882 := by decide +kernel

private noncomputable def run_root_9_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_9.v).add T4_10.v).add v.v) T1_2 T2_2 T3_9 T4_10 v

private theorem ok_root_9_10_0 : run_root_9_10 T5_0 suffix7882 = some suffix7882 := by decide +kernel

private theorem ok_root_9_10_1 : run_root_9_10 T5_1 suffix7882 = some suffix7882 := by decide +kernel

private theorem ok_root_9_10_2 : run_root_9_10 T5_2 suffix7882 = some suffix7887 := by decide +kernel

private theorem ok_root_9_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_9.l T4_10.l T5_3.l suffix7888 = some suffix7900 := by decide +kernel

private theorem ok_root_9_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_9.l T4_10.l T5_3.r suffix7900 = some suffix7938 := by decide +kernel

private theorem ok_root_9_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_9.l T4_10.r T5_3.l suffix7938 = some suffix7939 := by decide +kernel

private theorem ok_root_9_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_9.l T4_10.r T5_3.r suffix7939 = some suffix7944 := by decide +kernel

private theorem ok_root_9_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_9.r T4_10.l T5_3.l suffix7944 = some suffix7946 := by decide +kernel

private theorem ok_root_9_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_9.r T4_10.l T5_3.r suffix7946 = some suffix7951 := by decide +kernel

private theorem ok_root_9_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_9.r T4_10.r T5_3.l suffix7951 = some suffix7951 := by decide +kernel

private theorem ok_root_9_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_9.r T4_10.r T5_3.r suffix7951 = some suffix7952 := by decide +kernel

private theorem ok_root_9_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_9.l T4_10.l T5_3.l suffix7952 = some suffix7952 := by decide +kernel

private theorem ok_root_9_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.r T3_9.l T4_10.l T5_3.r suffix7952 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.r T3_9.l T4_10.r T5_3.l suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.r T3_9.l T4_10.r T5_3.r suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_9.r T4_10.l T5_3.l suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.r T3_9.r T4_10.l T5_3.r suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.r T3_9.r T4_10.r T5_3.l suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.r T3_9.r T4_10.r T5_3.r suffix7953 = some suffix7953 := by decide +kernel

private theorem ok_root_9_10_3_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix7954 = some suffix7955 := by decide +kernel

private theorem ok_root_9_10_3_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix7955 = some suffix7988 := by decide +kernel

private theorem ok_root_9_10_3_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix7988 = some suffix7989 := by decide +kernel

private theorem ok_root_9_10_3_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix7989 = some suffix8022 := by decide +kernel

private theorem ok_root_9_10_3_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix8022 = some suffix8023 := by decide +kernel

private theorem ok_root_9_10_3_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix8023 = some suffix8048 := by decide +kernel

private theorem ok_root_9_10_3_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix8048 = some suffix8049 := by decide +kernel

private theorem ok_root_9_10_3_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix8049 = some suffix8080 := by decide +kernel

private theorem ok_root_9_10_3_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix8080 = some suffix8080 := by decide +kernel

private theorem ok_root_9_10_3_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix8080 = some suffix8081 := by decide +kernel

private theorem ok_root_9_10_3_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix8081 = some suffix8081 := by decide +kernel

private theorem ok_root_9_10_3_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix8081 = some suffix8082 := by decide +kernel

private theorem ok_root_9_10_3_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix8082 = some suffix8082 := by decide +kernel

private theorem ok_root_9_10_3_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix8082 = some suffix8083 := by decide +kernel

private theorem ok_root_9_10_3_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix8083 = some suffix8083 := by decide +kernel

private theorem ok_root_9_10_3_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix8083 = some suffix8084 := by decide +kernel

private theorem ok_root_9_10_3_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_3.l.l suffix8084 = some suffix8085 := by decide +kernel

private theorem ok_root_9_10_3_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_3.l.r suffix8085 = some suffix8118 := by decide +kernel

private theorem ok_root_9_10_3_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_3.l.l suffix8118 = some suffix8119 := by decide +kernel

private theorem ok_root_9_10_3_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_3.l.r suffix8119 = some suffix8152 := by decide +kernel

private theorem ok_root_9_10_3_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_3.l.l suffix8152 = some suffix8153 := by decide +kernel

private theorem ok_root_9_10_3_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_3.l.r suffix8153 = some suffix8184 := by decide +kernel

private theorem ok_root_9_10_3_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_3.l.l suffix8184 = some suffix8185 := by decide +kernel

private theorem ok_root_9_10_3_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_3.l.r suffix8185 = some suffix8218 := by decide +kernel

private theorem ok_root_9_10_3_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_3.l.l suffix8218 = some suffix8218 := by decide +kernel

private theorem ok_root_9_10_3_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_3.l.r suffix8218 = some suffix8219 := by decide +kernel

private theorem ok_root_9_10_3_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_3.l.l suffix8219 = some suffix8220 := by decide +kernel

private theorem ok_root_9_10_3_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_3.l.r suffix8220 = some suffix8221 := by decide +kernel

private theorem ok_root_9_10_3_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_3.l.l suffix8221 = some suffix8221 := by decide +kernel

private theorem ok_root_9_10_3_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_3.l.r suffix8221 = some suffix8222 := by decide +kernel

private theorem ok_root_9_10_3_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_3.l.l suffix8222 = some suffix8223 := by decide +kernel

private theorem ok_root_9_10_3_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_3.l.r suffix8223 = some suffix8224 := by decide +kernel

private theorem ok_root_9_10_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.l T3_9.l T4_10.l T5_3.l suffix7953 = some suffix8224 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_9.l T4_10.l T5_3.l suffix7954 = some suffix8224
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7955)
            · exact ok_root_9_10_3_b16_b0
            · exact ok_root_9_10_3_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
            · exact ok_root_9_10_3_b16_b2
            · exact ok_root_9_10_3_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8023)
            · exact ok_root_9_10_3_b16_b4
            · exact ok_root_9_10_3_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
            · exact ok_root_9_10_3_b16_b6
            · exact ok_root_9_10_3_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
            · exact ok_root_9_10_3_b16_b8
            · exact ok_root_9_10_3_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_9_10_3_b16_b10
            · exact ok_root_9_10_3_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
            · exact ok_root_9_10_3_b16_b12
            · exact ok_root_9_10_3_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_9_10_3_b16_b14
            · exact ok_root_9_10_3_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
            · exact ok_root_9_10_3_b16_b16
            · exact ok_root_9_10_3_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8119)
            · exact ok_root_9_10_3_b16_b18
            · exact ok_root_9_10_3_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
            · exact ok_root_9_10_3_b16_b20
            · exact ok_root_9_10_3_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8185)
            · exact ok_root_9_10_3_b16_b22
            · exact ok_root_9_10_3_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
            · exact ok_root_9_10_3_b16_b24
            · exact ok_root_9_10_3_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8220)
            · exact ok_root_9_10_3_b16_b26
            · exact ok_root_9_10_3_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_9_10_3_b16_b28
            · exact ok_root_9_10_3_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
            · exact ok_root_9_10_3_b16_b30
            · exact ok_root_9_10_3_b16_b31

private theorem ok_root_9_10_3_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_3.r.l suffix8225 = some suffix8258 := by decide +kernel

private theorem ok_root_9_10_3_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.l T5_3.r.r suffix8258 = some suffix8259 := by decide +kernel

private theorem ok_root_9_10_3_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_3.r.l suffix8259 = some suffix8292 := by decide +kernel

private theorem ok_root_9_10_3_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.l.r T5_3.r.r suffix8292 = some suffix8321 := by decide +kernel

private theorem ok_root_9_10_3_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_3.r.l suffix8321 = some suffix8354 := by decide +kernel

private theorem ok_root_9_10_3_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.l T5_3.r.r suffix8354 = some suffix8355 := by decide +kernel

private theorem ok_root_9_10_3_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_3.r.l suffix8355 = some suffix8388 := by decide +kernel

private theorem ok_root_9_10_3_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.l.r T5_3.r.r suffix8388 = some suffix8421 := by decide +kernel

private theorem ok_root_9_10_3_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_3.r.l suffix8421 = some suffix8422 := by decide +kernel

private theorem ok_root_9_10_3_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.l T5_3.r.r suffix8422 = some suffix8423 := by decide +kernel

private theorem ok_root_9_10_3_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_3.r.l suffix8423 = some suffix8424 := by decide +kernel

private theorem ok_root_9_10_3_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.l.r T5_3.r.r suffix8424 = some suffix8425 := by decide +kernel

private theorem ok_root_9_10_3_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_3.r.l suffix8425 = some suffix8426 := by decide +kernel

private theorem ok_root_9_10_3_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.l T5_3.r.r suffix8426 = some suffix8427 := by decide +kernel

private theorem ok_root_9_10_3_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_3.r.l suffix8427 = some suffix8428 := by decide +kernel

private theorem ok_root_9_10_3_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.l.r T5_3.r.r suffix8428 = some suffix8429 := by decide +kernel

private theorem ok_root_9_10_3_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_3.r.l suffix8429 = some suffix8460 := by decide +kernel

private theorem ok_root_9_10_3_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.l T5_3.r.r suffix8460 = some suffix8461 := by decide +kernel

private theorem ok_root_9_10_3_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_3.r.l suffix8461 = some suffix8494 := by decide +kernel

private theorem ok_root_9_10_3_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.l.r T5_3.r.r suffix8494 = some suffix8525 := by decide +kernel

private theorem ok_root_9_10_3_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_3.r.l suffix8525 = some suffix8558 := by decide +kernel

private theorem ok_root_9_10_3_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.l T5_3.r.r suffix8558 = some suffix8559 := by decide +kernel

private theorem ok_root_9_10_3_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_3.r.l suffix8559 = some suffix8592 := by decide +kernel

private theorem ok_root_9_10_3_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.l.r T5_3.r.r suffix8592 = some suffix8625 := by decide +kernel

private theorem ok_root_9_10_3_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_3.r.l suffix8625 = some suffix8626 := by decide +kernel

private theorem ok_root_9_10_3_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.l T5_3.r.r suffix8626 = some suffix8627 := by decide +kernel

private theorem ok_root_9_10_3_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_3.r.l suffix8627 = some suffix8628 := by decide +kernel

private theorem ok_root_9_10_3_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.l.r T5_3.r.r suffix8628 = some suffix8629 := by decide +kernel

private theorem ok_root_9_10_3_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_3.r.l suffix8629 = some suffix8630 := by decide +kernel

private theorem ok_root_9_10_3_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.l T5_3.r.r suffix8630 = some suffix8631 := by decide +kernel

private theorem ok_root_9_10_3_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_3.r.l suffix8631 = some suffix8662 := by decide +kernel

private theorem ok_root_9_10_3_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.l.r T5_3.r.r suffix8662 = some suffix8687 := by decide +kernel

private theorem ok_root_9_10_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.l T3_9.l T4_10.l T5_3.r suffix8224 = some suffix8687 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_9.l T4_10.l T5_3.r suffix8225 = some suffix8687
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8258)
            · exact ok_root_9_10_3_b17_b0
            · exact ok_root_9_10_3_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8292)
            · exact ok_root_9_10_3_b17_b2
            · exact ok_root_9_10_3_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
            · exact ok_root_9_10_3_b17_b4
            · exact ok_root_9_10_3_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
            · exact ok_root_9_10_3_b17_b6
            · exact ok_root_9_10_3_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8422)
            · exact ok_root_9_10_3_b17_b8
            · exact ok_root_9_10_3_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
            · exact ok_root_9_10_3_b17_b10
            · exact ok_root_9_10_3_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8426)
            · exact ok_root_9_10_3_b17_b12
            · exact ok_root_9_10_3_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
            · exact ok_root_9_10_3_b17_b14
            · exact ok_root_9_10_3_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8460)
            · exact ok_root_9_10_3_b17_b16
            · exact ok_root_9_10_3_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8494)
            · exact ok_root_9_10_3_b17_b18
            · exact ok_root_9_10_3_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
            · exact ok_root_9_10_3_b17_b20
            · exact ok_root_9_10_3_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
            · exact ok_root_9_10_3_b17_b22
            · exact ok_root_9_10_3_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8626)
            · exact ok_root_9_10_3_b17_b24
            · exact ok_root_9_10_3_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8628)
            · exact ok_root_9_10_3_b17_b26
            · exact ok_root_9_10_3_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
            · exact ok_root_9_10_3_b17_b28
            · exact ok_root_9_10_3_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8662)
            · exact ok_root_9_10_3_b17_b30
            · exact ok_root_9_10_3_b17_b31

private theorem ok_root_9_10_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.l T3_9.l T4_10.r T5_3.l suffix8687 = some suffix8841 := by decide +kernel

private theorem ok_root_9_10_3_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.l suffix8842 = some suffix8862 := by decide +kernel

private theorem ok_root_9_10_3_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.r suffix8862 = some suffix8863 := by decide +kernel

private theorem ok_root_9_10_3_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.l suffix8863 = some suffix8864 := by decide +kernel

private theorem ok_root_9_10_3_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.r suffix8864 = some suffix8865 := by decide +kernel

private theorem ok_root_9_10_3_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.l suffix8865 = some suffix8892 := by decide +kernel

private theorem ok_root_9_10_3_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.r suffix8892 = some suffix8909 := by decide +kernel

private theorem ok_root_9_10_3_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.l suffix8909 = some suffix8910 := by decide +kernel

private theorem ok_root_9_10_3_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.r suffix8910 = some suffix8911 := by decide +kernel

private theorem ok_root_9_10_3_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.l suffix8911 = some suffix8912 := by decide +kernel

private theorem ok_root_9_10_3_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.r suffix8912 = some suffix8913 := by decide +kernel

private theorem ok_root_9_10_3_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.l suffix8913 = some suffix8913 := by decide +kernel

private theorem ok_root_9_10_3_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.r suffix8913 = some suffix8913 := by decide +kernel

private theorem ok_root_9_10_3_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.l suffix8913 = some suffix8914 := by decide +kernel

private theorem ok_root_9_10_3_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.r suffix8914 = some suffix8915 := by decide +kernel

private theorem ok_root_9_10_3_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.l suffix8915 = some suffix8915 := by decide +kernel

private theorem ok_root_9_10_3_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.r suffix8915 = some suffix8915 := by decide +kernel

private theorem ok_root_9_10_3_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.l suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_9_10_3_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.r.l T5_3.r.r suffix8948 = some suffix8975 := by decide +kernel

private theorem ok_root_9_10_3_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.l suffix8975 = some suffix8991 := by decide +kernel

private theorem ok_root_9_10_3_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.l T4_10.r.r T5_3.r.r suffix8991 = some suffix8996 := by decide +kernel

private theorem ok_root_9_10_3_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.l suffix8996 = some suffix9029 := by decide +kernel

private theorem ok_root_9_10_3_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.r.l T5_3.r.r suffix9029 = some suffix9062 := by decide +kernel

private theorem ok_root_9_10_3_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.l suffix9062 = some suffix9087 := by decide +kernel

private theorem ok_root_9_10_3_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.l T3_9.l.r T4_10.r.r T5_3.r.r suffix9087 = some suffix9102 := by decide +kernel

private theorem ok_root_9_10_3_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.l suffix9102 = some suffix9116 := by decide +kernel

private theorem ok_root_9_10_3_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.r.l T5_3.r.r suffix9116 = some suffix9122 := by decide +kernel

private theorem ok_root_9_10_3_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.l suffix9122 = some suffix9123 := by decide +kernel

private theorem ok_root_9_10_3_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.l T4_10.r.r T5_3.r.r suffix9123 = some suffix9124 := by decide +kernel

private theorem ok_root_9_10_3_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.l suffix9124 = some suffix9149 := by decide +kernel

private theorem ok_root_9_10_3_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.r.l T5_3.r.r suffix9149 = some suffix9166 := by decide +kernel

private theorem ok_root_9_10_3_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.l suffix9166 = some suffix9167 := by decide +kernel

private theorem ok_root_9_10_3_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.l.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_2.l.r T3_9.l.r T4_10.r.r T5_3.r.r suffix9167 = some suffix9169 := by decide +kernel

private theorem ok_root_9_10_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.l T3_9.l T4_10.r T5_3.r suffix8841 = some suffix9169 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.l T3_9.l T4_10.r T5_3.r suffix8842 = some suffix9169
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8862)
            · exact ok_root_9_10_3_b19_b0
            · exact ok_root_9_10_3_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8864)
            · exact ok_root_9_10_3_b19_b2
            · exact ok_root_9_10_3_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8892)
            · exact ok_root_9_10_3_b19_b4
            · exact ok_root_9_10_3_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8910)
            · exact ok_root_9_10_3_b19_b6
            · exact ok_root_9_10_3_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8912)
            · exact ok_root_9_10_3_b19_b8
            · exact ok_root_9_10_3_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
            · exact ok_root_9_10_3_b19_b10
            · exact ok_root_9_10_3_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8914)
            · exact ok_root_9_10_3_b19_b12
            · exact ok_root_9_10_3_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_9_10_3_b19_b14
            · exact ok_root_9_10_3_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_9_10_3_b19_b16
            · exact ok_root_9_10_3_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8991)
            · exact ok_root_9_10_3_b19_b18
            · exact ok_root_9_10_3_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9062)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9029)
            · exact ok_root_9_10_3_b19_b20
            · exact ok_root_9_10_3_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
            · exact ok_root_9_10_3_b19_b22
            · exact ok_root_9_10_3_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
            · exact ok_root_9_10_3_b19_b24
            · exact ok_root_9_10_3_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9123)
            · exact ok_root_9_10_3_b19_b26
            · exact ok_root_9_10_3_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
            · exact ok_root_9_10_3_b19_b28
            · exact ok_root_9_10_3_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9167)
            · exact ok_root_9_10_3_b19_b30
            · exact ok_root_9_10_3_b19_b31

private theorem ok_root_9_10_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.l T3_9.r T4_10.l T5_3.l suffix9169 = some suffix9240 := by decide +kernel

private theorem ok_root_9_10_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.l T3_9.r T4_10.l T5_3.r suffix9240 = some suffix9402 := by decide +kernel

private theorem ok_root_9_10_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.l T3_9.r T4_10.r T5_3.l suffix9402 = some suffix9436 := by decide +kernel

private theorem ok_root_9_10_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.l T3_9.r T4_10.r T5_3.r suffix9436 = some suffix9605 := by decide +kernel

private theorem ok_root_9_10_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.r T3_9.l T4_10.l T5_3.l suffix9605 = some suffix9606 := by decide +kernel

private theorem ok_root_9_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.r T3_9.l T4_10.l T5_3.r suffix9606 = some suffix9607 := by decide +kernel

private theorem ok_root_9_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.r T3_9.l T4_10.r T5_3.l suffix9607 = some suffix9607 := by decide +kernel

private theorem ok_root_9_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.r T3_9.l T4_10.r T5_3.r suffix9607 = some suffix9610 := by decide +kernel

private theorem ok_root_9_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_2.r T3_9.r T4_10.l T5_3.l suffix9610 = some suffix9611 := by decide +kernel

private theorem ok_root_9_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_2.r T3_9.r T4_10.l T5_3.r suffix9611 = some suffix9612 := by decide +kernel

private theorem ok_root_9_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_2.r T3_9.r T4_10.r T5_3.l suffix9612 = some suffix9612 := by decide +kernel

private theorem ok_root_9_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_2.r T3_9.r T4_10.r T5_3.r suffix9612 = some suffix9616 := by decide +kernel

private theorem ok_root_9_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_9.v).add T4_10.v).add T5_3.v) T1_2 T2_2 T3_9 T4_10 T5_3 suffix7887 = some suffix9616 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_9 T4_10 T5_3 suffix7888 = some suffix9616
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_9_10_3_b0
            · exact ok_root_9_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7939)
            · exact ok_root_9_10_3_b2
            · exact ok_root_9_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
            · exact ok_root_9_10_3_b4
            · exact ok_root_9_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
            · exact ok_root_9_10_3_b6
            · exact ok_root_9_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_9_10_3_b8
            · exact ok_root_9_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
            · exact ok_root_9_10_3_b10
            · exact ok_root_9_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
            · exact ok_root_9_10_3_b12
            · exact ok_root_9_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7953)
            · exact ok_root_9_10_3_b14
            · exact ok_root_9_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9605)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8224)
            · exact ok_root_9_10_3_b16
            · exact ok_root_9_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
            · exact ok_root_9_10_3_b18
            · exact ok_root_9_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9240)
            · exact ok_root_9_10_3_b20
            · exact ok_root_9_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9436)
            · exact ok_root_9_10_3_b22
            · exact ok_root_9_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9606)
            · exact ok_root_9_10_3_b24
            · exact ok_root_9_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
            · exact ok_root_9_10_3_b26
            · exact ok_root_9_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9611)
            · exact ok_root_9_10_3_b28
            · exact ok_root_9_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
            · exact ok_root_9_10_3_b30
            · exact ok_root_9_10_3_b31

private theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix9616 = some suffix9683 := by decide +kernel

private theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix9683 = some suffix9684 := by decide +kernel

private theorem ok_root_9_10_6 : run_root_9_10 T5_6 suffix9684 = some suffix9685 := by decide +kernel

private theorem ok_root_9_10_7 : run_root_9_10 T5_7 suffix9685 = some suffix9686 := by decide +kernel

private theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix9686 = some suffix9686 := by decide +kernel

private theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix9686 = some suffix9686 := by decide +kernel

private theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix9686 = some suffix9686 := by decide +kernel

private theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix9686 = some suffix9686 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix7882 = some suffix9686 := by
  have h12 : allH [] run_root_9_10 suffix9686 = some suffix9686 := rfl
  have h11 := prepend (f := run_root_9_10) ok_root_9_10_11 h12
  have h10 := prepend (f := run_root_9_10) ok_root_9_10_10 h11
  have h9 := prepend (f := run_root_9_10) ok_root_9_10_9 h10
  have h8 := prepend (f := run_root_9_10) ok_root_9_10_8 h9
  have h7 := prepend (f := run_root_9_10) ok_root_9_10_7 h8
  have h6 := prepend (f := run_root_9_10) ok_root_9_10_6 h7
  have h5 := prepend (f := run_root_9_10) ok_root_9_10_5 h6
  have h4 := prepend (f := run_root_9_10) ok_root_9_10_4 h5
  have h3 := prepend (f := run_root_9_10) ok_root_9_10_3 h4
  have h2 := prepend (f := run_root_9_10) ok_root_9_10_2 h3
  have h1 := prepend (f := run_root_9_10) ok_root_9_10_1 h2
  have h0 := prepend (f := run_root_9_10) ok_root_9_10_0 h1
  exact h0

private theorem ok_root_9_11 : run_root_9 T4_11 suffix9686 = some suffix9694 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix7833 = some suffix9694 := by
  have h12 : allH [] run_root_9 suffix9694 = some suffix9694 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix9694 = some suffix9733 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix9733 = some suffix9756 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_2.v) T1_2 T2_2 L3 L4 L5 suffix0 = some suffix9756 := by
  have h12 : allH [] run_root suffix9756 = some suffix9756 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_2 L3 L4 L5 hs_2_2 = true := by
  rw [Replay02_02.original]
  exact Replay02_02.checked
#print axioms sub2_2_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
