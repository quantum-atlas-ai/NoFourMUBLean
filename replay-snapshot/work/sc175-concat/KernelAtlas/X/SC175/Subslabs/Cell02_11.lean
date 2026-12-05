import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell02_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_11.v).add v.v) T1_2 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_1.v).add v.v) T1_2 T2_11 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix44 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix44 = some suffix44 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix44 = some suffix46 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix46 = some suffix172 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix172 = some suffix367 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix367 = some suffix370 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix370 = some suffix373 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix373 = some suffix381 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix381 = some suffix385 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix385 = some suffix387 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix43 = some suffix387 := by
  have h12 : allH [] run_root_1 suffix387 = some suffix387 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix387 = some suffix433 := by decide +kernel

private noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_3.v).add v.v) T1_2 T2_11 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix433 = some suffix435 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix435 = some suffix436 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix436 = some suffix436 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix436 = some suffix437 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix437 = some suffix447 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix447 = some suffix680 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix680 = some suffix716 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix716 = some suffix717 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix717 = some suffix717 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix717 = some suffix719 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix719 = some suffix721 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix721 = some suffix723 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix433 = some suffix723 := by
  have h12 : allH [] run_root_3 suffix723 = some suffix723 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add v.v) T1_2 T2_11 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix723 = some suffix723 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix723 = some suffix723 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix723 = some suffix727 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix727 = some suffix733 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix733 = some suffix795 := by decide +kernel

private noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_5.v).add v.v) T1_2 T2_11 T3_4 T4_5 v

private theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.l suffix796 = some suffix890 := by decide +kernel

private theorem ok_root_4_5_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix891 = some suffix892 := by decide +kernel

private theorem ok_root_4_5_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix892 = some suffix893 := by decide +kernel

private theorem ok_root_4_5_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix893 = some suffix926 := by decide +kernel

private theorem ok_root_4_5_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix926 = some suffix955 := by decide +kernel

private theorem ok_root_4_5_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix955 = some suffix956 := by decide +kernel

private theorem ok_root_4_5_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix956 = some suffix957 := by decide +kernel

private theorem ok_root_4_5_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix957 = some suffix988 := by decide +kernel

private theorem ok_root_4_5_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix988 = some suffix1009 := by decide +kernel

private theorem ok_root_4_5_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1009 = some suffix1010 := by decide +kernel

private theorem ok_root_4_5_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1010 = some suffix1011 := by decide +kernel

private theorem ok_root_4_5_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1011 = some suffix1012 := by decide +kernel

private theorem ok_root_4_5_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1012 = some suffix1013 := by decide +kernel

private theorem ok_root_4_5_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1013 = some suffix1014 := by decide +kernel

private theorem ok_root_4_5_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1014 = some suffix1015 := by decide +kernel

private theorem ok_root_4_5_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1015 = some suffix1031 := by decide +kernel

private theorem ok_root_4_5_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1031 = some suffix1050 := by decide +kernel

private theorem ok_root_4_5_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_4_5_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1051 = some suffix1052 := by decide +kernel

private theorem ok_root_4_5_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1052 = some suffix1085 := by decide +kernel

private theorem ok_root_4_5_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1085 = some suffix1118 := by decide +kernel

private theorem ok_root_4_5_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1118 = some suffix1148 := by decide +kernel

private theorem ok_root_4_5_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1148 = some suffix1174 := by decide +kernel

private theorem ok_root_4_5_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1174 = some suffix1207 := by decide +kernel

private theorem ok_root_4_5_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1207 = some suffix1240 := by decide +kernel

private theorem ok_root_4_5_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1240 = some suffix1241 := by decide +kernel

private theorem ok_root_4_5_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1241 = some suffix1242 := by decide +kernel

private theorem ok_root_4_5_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1242 = some suffix1275 := by decide +kernel

private theorem ok_root_4_5_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1275 = some suffix1308 := by decide +kernel

private theorem ok_root_4_5_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1308 = some suffix1319 := by decide +kernel

private theorem ok_root_4_5_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1319 = some suffix1337 := by decide +kernel

private theorem ok_root_4_5_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1337 = some suffix1367 := by decide +kernel

private theorem ok_root_4_5_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1367 = some suffix1400 := by decide +kernel

private theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.r suffix890 = some suffix1400 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.l T5_0.r suffix891 = some suffix1400
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_4_5_0_b1_b0
            · exact ok_root_4_5_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_4_5_0_b1_b2
            · exact ok_root_4_5_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
            · exact ok_root_4_5_0_b1_b4
            · exact ok_root_4_5_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_4_5_0_b1_b6
            · exact ok_root_4_5_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
            · exact ok_root_4_5_0_b1_b8
            · exact ok_root_4_5_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
            · exact ok_root_4_5_0_b1_b10
            · exact ok_root_4_5_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_4_5_0_b1_b12
            · exact ok_root_4_5_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
            · exact ok_root_4_5_0_b1_b14
            · exact ok_root_4_5_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_4_5_0_b1_b16
            · exact ok_root_4_5_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_4_5_0_b1_b18
            · exact ok_root_4_5_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_4_5_0_b1_b20
            · exact ok_root_4_5_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
            · exact ok_root_4_5_0_b1_b22
            · exact ok_root_4_5_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
            · exact ok_root_4_5_0_b1_b24
            · exact ok_root_4_5_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
            · exact ok_root_4_5_0_b1_b26
            · exact ok_root_4_5_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_4_5_0_b1_b28
            · exact ok_root_4_5_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_4_5_0_b1_b30
            · exact ok_root_4_5_0_b1_b31

private theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.l suffix1400 = some suffix1522 := by decide +kernel

private theorem ok_root_4_5_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1523 = some suffix1556 := by decide +kernel

private theorem ok_root_4_5_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix1556 = some suffix1588 := by decide +kernel

private theorem ok_root_4_5_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix1588 = some suffix1614 := by decide +kernel

private theorem ok_root_4_5_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1614 = some suffix1628 := by decide +kernel

private theorem ok_root_4_5_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1628 = some suffix1661 := by decide +kernel

private theorem ok_root_4_5_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1661 = some suffix1692 := by decide +kernel

private theorem ok_root_4_5_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1692 = some suffix1725 := by decide +kernel

private theorem ok_root_4_5_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1725 = some suffix1752 := by decide +kernel

private theorem ok_root_4_5_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1752 = some suffix1783 := by decide +kernel

private theorem ok_root_4_5_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1783 = some suffix1816 := by decide +kernel

private theorem ok_root_4_5_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1816 = some suffix1817 := by decide +kernel

private theorem ok_root_4_5_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1817 = some suffix1843 := by decide +kernel

private theorem ok_root_4_5_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1843 = some suffix1873 := by decide +kernel

private theorem ok_root_4_5_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1873 = some suffix1905 := by decide +kernel

private theorem ok_root_4_5_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1905 = some suffix1935 := by decide +kernel

private theorem ok_root_4_5_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1935 = some suffix1968 := by decide +kernel

private theorem ok_root_4_5_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix1968 = some suffix2001 := by decide +kernel

private theorem ok_root_4_5_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix2001 = some suffix2034 := by decide +kernel

private theorem ok_root_4_5_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix2034 = some suffix2067 := by decide +kernel

private theorem ok_root_4_5_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix2067 = some suffix2099 := by decide +kernel

private theorem ok_root_4_5_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix2099 = some suffix2132 := by decide +kernel

private theorem ok_root_4_5_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix2132 = some suffix2165 := by decide +kernel

private theorem ok_root_4_5_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix2165 = some suffix2198 := by decide +kernel

private theorem ok_root_4_5_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix2198 = some suffix2231 := by decide +kernel

private theorem ok_root_4_5_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix2231 = some suffix2264 := by decide +kernel

private theorem ok_root_4_5_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix2264 = some suffix2297 := by decide +kernel

private theorem ok_root_4_5_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix2297 = some suffix2330 := by decide +kernel

private theorem ok_root_4_5_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix2330 = some suffix2363 := by decide +kernel

private theorem ok_root_4_5_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix2363 = some suffix2396 := by decide +kernel

private theorem ok_root_4_5_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix2396 = some suffix2429 := by decide +kernel

private theorem ok_root_4_5_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix2429 = some suffix2462 := by decide +kernel

private theorem ok_root_4_5_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix2462 = some suffix2495 := by decide +kernel

private theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.r suffix1522 = some suffix2495 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.r T5_0.r suffix1523 = some suffix2495
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1556)
            · exact ok_root_4_5_0_b3_b0
            · exact ok_root_4_5_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1614)
            · exact ok_root_4_5_0_b3_b2
            · exact ok_root_4_5_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_4_5_0_b3_b4
            · exact ok_root_4_5_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1725)
            · exact ok_root_4_5_0_b3_b6
            · exact ok_root_4_5_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
            · exact ok_root_4_5_0_b3_b8
            · exact ok_root_4_5_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_4_5_0_b3_b10
            · exact ok_root_4_5_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
            · exact ok_root_4_5_0_b3_b12
            · exact ok_root_4_5_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
            · exact ok_root_4_5_0_b3_b14
            · exact ok_root_4_5_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2099)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_4_5_0_b3_b16
            · exact ok_root_4_5_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_4_5_0_b3_b18
            · exact ok_root_4_5_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2132)
            · exact ok_root_4_5_0_b3_b20
            · exact ok_root_4_5_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2198)
            · exact ok_root_4_5_0_b3_b22
            · exact ok_root_4_5_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_4_5_0_b3_b24
            · exact ok_root_4_5_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_4_5_0_b3_b26
            · exact ok_root_4_5_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_4_5_0_b3_b28
            · exact ok_root_4_5_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_4_5_0_b3_b30
            · exact ok_root_4_5_0_b3_b31

private theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.l suffix2495 = some suffix2500 := by decide +kernel

private theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_0.r suffix2500 = some suffix2621 := by decide +kernel

private theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.l suffix2621 = some suffix2630 := by decide +kernel

private theorem ok_root_4_5_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix2631 = some suffix2646 := by decide +kernel

private theorem ok_root_4_5_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix2646 = some suffix2655 := by decide +kernel

private theorem ok_root_4_5_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix2655 = some suffix2666 := by decide +kernel

private theorem ok_root_4_5_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix2666 = some suffix2676 := by decide +kernel

private theorem ok_root_4_5_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix2676 = some suffix2676 := by decide +kernel

private theorem ok_root_4_5_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix2676 = some suffix2676 := by decide +kernel

private theorem ok_root_4_5_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix2676 = some suffix2676 := by decide +kernel

private theorem ok_root_4_5_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix2676 = some suffix2676 := by decide +kernel

private theorem ok_root_4_5_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix2676 = some suffix2686 := by decide +kernel

private theorem ok_root_4_5_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix2686 = some suffix2699 := by decide +kernel

private theorem ok_root_4_5_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix2699 = some suffix2710 := by decide +kernel

private theorem ok_root_4_5_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix2710 = some suffix2730 := by decide +kernel

private theorem ok_root_4_5_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix2730 = some suffix2730 := by decide +kernel

private theorem ok_root_4_5_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix2730 = some suffix2730 := by decide +kernel

private theorem ok_root_4_5_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix2730 = some suffix2730 := by decide +kernel

private theorem ok_root_4_5_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix2730 = some suffix2731 := by decide +kernel

private theorem ok_root_4_5_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix2731 = some suffix2764 := by decide +kernel

private theorem ok_root_4_5_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix2764 = some suffix2795 := by decide +kernel

private theorem ok_root_4_5_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix2795 = some suffix2827 := by decide +kernel

private theorem ok_root_4_5_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix2827 = some suffix2859 := by decide +kernel

private theorem ok_root_4_5_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix2859 = some suffix2860 := by decide +kernel

private theorem ok_root_4_5_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix2860 = some suffix2861 := by decide +kernel

private theorem ok_root_4_5_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix2861 = some suffix2862 := by decide +kernel

private theorem ok_root_4_5_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix2862 = some suffix2863 := by decide +kernel

private theorem ok_root_4_5_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix2863 = some suffix2894 := by decide +kernel

private theorem ok_root_4_5_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix2894 = some suffix2927 := by decide +kernel

private theorem ok_root_4_5_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix2927 = some suffix2958 := by decide +kernel

private theorem ok_root_4_5_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix2958 = some suffix2991 := by decide +kernel

private theorem ok_root_4_5_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix2991 = some suffix2992 := by decide +kernel

private theorem ok_root_4_5_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix2992 = some suffix2993 := by decide +kernel

private theorem ok_root_4_5_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix2993 = some suffix2994 := by decide +kernel

private theorem ok_root_4_5_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix2994 = some suffix2995 := by decide +kernel

private theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.r suffix2630 = some suffix2995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.r T4_5.r T5_0.r suffix2631 = some suffix2995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2731)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
            · exact ok_root_4_5_0_b7_b0
            · exact ok_root_4_5_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_4_5_0_b7_b2
            · exact ok_root_4_5_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_4_5_0_b7_b4
            · exact ok_root_4_5_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_4_5_0_b7_b6
            · exact ok_root_4_5_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
            · exact ok_root_4_5_0_b7_b8
            · exact ok_root_4_5_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_4_5_0_b7_b10
            · exact ok_root_4_5_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_5_0_b7_b12
            · exact ok_root_4_5_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
            · exact ok_root_4_5_0_b7_b14
            · exact ok_root_4_5_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
            · exact ok_root_4_5_0_b7_b16
            · exact ok_root_4_5_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_4_5_0_b7_b18
            · exact ok_root_4_5_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
            · exact ok_root_4_5_0_b7_b20
            · exact ok_root_4_5_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_4_5_0_b7_b22
            · exact ok_root_4_5_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
            · exact ok_root_4_5_0_b7_b24
            · exact ok_root_4_5_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_4_5_0_b7_b26
            · exact ok_root_4_5_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_4_5_0_b7_b28
            · exact ok_root_4_5_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
            · exact ok_root_4_5_0_b7_b30
            · exact ok_root_4_5_0_b7_b31

private theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.l suffix2995 = some suffix2996 := by decide +kernel

private theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_0.r suffix2996 = some suffix3028 := by decide +kernel

private theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.l suffix3028 = some suffix3031 := by decide +kernel

private theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_0.r suffix3031 = some suffix3217 := by decide +kernel

private theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.l suffix3217 = some suffix3217 := by decide +kernel

private theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_0.r suffix3217 = some suffix3220 := by decide +kernel

private theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.l suffix3220 = some suffix3221 := by decide +kernel

private theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_0.r suffix3221 = some suffix3300 := by decide +kernel

private theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.l suffix3300 = some suffix3402 := by decide +kernel

private theorem ok_root_4_5_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix3403 = some suffix3436 := by decide +kernel

private theorem ok_root_4_5_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix3436 = some suffix3437 := by decide +kernel

private theorem ok_root_4_5_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix3437 = some suffix3470 := by decide +kernel

private theorem ok_root_4_5_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix3470 = some suffix3503 := by decide +kernel

private theorem ok_root_4_5_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix3503 = some suffix3536 := by decide +kernel

private theorem ok_root_4_5_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix3536 = some suffix3569 := by decide +kernel

private theorem ok_root_4_5_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix3569 = some suffix3602 := by decide +kernel

private theorem ok_root_4_5_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix3602 = some suffix3635 := by decide +kernel

private theorem ok_root_4_5_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_4_5_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_4_5_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix3637 = some suffix3670 := by decide +kernel

private theorem ok_root_4_5_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix3670 = some suffix3703 := by decide +kernel

private theorem ok_root_4_5_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix3703 = some suffix3729 := by decide +kernel

private theorem ok_root_4_5_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix3729 = some suffix3761 := by decide +kernel

private theorem ok_root_4_5_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix3761 = some suffix3794 := by decide +kernel

private theorem ok_root_4_5_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix3794 = some suffix3827 := by decide +kernel

private theorem ok_root_4_5_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.l suffix3827 = some suffix3828 := by decide +kernel

private theorem ok_root_4_5_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_0.r.r suffix3828 = some suffix3829 := by decide +kernel

private theorem ok_root_4_5_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.l suffix3829 = some suffix3857 := by decide +kernel

private theorem ok_root_4_5_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_0.r.r suffix3857 = some suffix3889 := by decide +kernel

private theorem ok_root_4_5_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.l suffix3889 = some suffix3918 := by decide +kernel

private theorem ok_root_4_5_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_0.r.r suffix3918 = some suffix3948 := by decide +kernel

private theorem ok_root_4_5_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.l suffix3948 = some suffix3981 := by decide +kernel

private theorem ok_root_4_5_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_0.r.r suffix3981 = some suffix4014 := by decide +kernel

private theorem ok_root_4_5_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.l suffix4014 = some suffix4015 := by decide +kernel

private theorem ok_root_4_5_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_0.r.r suffix4015 = some suffix4016 := by decide +kernel

private theorem ok_root_4_5_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.l suffix4016 = some suffix4040 := by decide +kernel

private theorem ok_root_4_5_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_0.r.r suffix4040 = some suffix4073 := by decide +kernel

private theorem ok_root_4_5_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.l suffix4073 = some suffix4096 := by decide +kernel

private theorem ok_root_4_5_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_0.r.r suffix4096 = some suffix4129 := by decide +kernel

private theorem ok_root_4_5_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.l suffix4129 = some suffix4162 := by decide +kernel

private theorem ok_root_4_5_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_0.r.r suffix4162 = some suffix4195 := by decide +kernel

private theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.r suffix3402 = some suffix4195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.l T5_0.r suffix3403 = some suffix4195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3436)
            · exact ok_root_4_5_0_b17_b0
            · exact ok_root_4_5_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3470)
            · exact ok_root_4_5_0_b17_b2
            · exact ok_root_4_5_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_4_5_0_b17_b4
            · exact ok_root_4_5_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_4_5_0_b17_b6
            · exact ok_root_4_5_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_4_5_0_b17_b8
            · exact ok_root_4_5_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_5_0_b17_b10
            · exact ok_root_4_5_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_4_5_0_b17_b12
            · exact ok_root_4_5_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3794)
            · exact ok_root_4_5_0_b17_b14
            · exact ok_root_4_5_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_4_5_0_b17_b16
            · exact ok_root_4_5_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_4_5_0_b17_b18
            · exact ok_root_4_5_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
            · exact ok_root_4_5_0_b17_b20
            · exact ok_root_4_5_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_4_5_0_b17_b22
            · exact ok_root_4_5_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
            · exact ok_root_4_5_0_b17_b24
            · exact ok_root_4_5_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4040)
            · exact ok_root_4_5_0_b17_b26
            · exact ok_root_4_5_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
            · exact ok_root_4_5_0_b17_b28
            · exact ok_root_4_5_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
            · exact ok_root_4_5_0_b17_b30
            · exact ok_root_4_5_0_b17_b31

private theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_0.l suffix4195 = some suffix4274 := by decide +kernel

private theorem ok_root_4_5_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix4275 = some suffix4308 := by decide +kernel

private theorem ok_root_4_5_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix4308 = some suffix4341 := by decide +kernel

private theorem ok_root_4_5_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix4341 = some suffix4370 := by decide +kernel

private theorem ok_root_4_5_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix4370 = some suffix4403 := by decide +kernel

private theorem ok_root_4_5_0_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix4403 = some suffix4436 := by decide +kernel

private theorem ok_root_4_5_0_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix4436 = some suffix4469 := by decide +kernel

private theorem ok_root_4_5_0_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix4469 = some suffix4502 := by decide +kernel

private theorem ok_root_4_5_0_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix4502 = some suffix4535 := by decide +kernel

private theorem ok_root_4_5_0_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix4535 = some suffix4568 := by decide +kernel

private theorem ok_root_4_5_0_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix4568 = some suffix4601 := by decide +kernel

private theorem ok_root_4_5_0_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix4601 = some suffix4630 := by decide +kernel

private theorem ok_root_4_5_0_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix4630 = some suffix4663 := by decide +kernel

private theorem ok_root_4_5_0_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix4663 = some suffix4696 := by decide +kernel

private theorem ok_root_4_5_0_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix4696 = some suffix4729 := by decide +kernel

private theorem ok_root_4_5_0_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix4729 = some suffix4762 := by decide +kernel

private theorem ok_root_4_5_0_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix4762 = some suffix4795 := by decide +kernel

private theorem ok_root_4_5_0_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.l suffix4795 = some suffix4815 := by decide +kernel

private theorem ok_root_4_5_0_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_0.r.r suffix4815 = some suffix4848 := by decide +kernel

private theorem ok_root_4_5_0_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.l suffix4848 = some suffix4858 := by decide +kernel

private theorem ok_root_4_5_0_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_0.r.r suffix4858 = some suffix4881 := by decide +kernel

private theorem ok_root_4_5_0_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.l suffix4881 = some suffix4914 := by decide +kernel

private theorem ok_root_4_5_0_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_0.r.r suffix4914 = some suffix4947 := by decide +kernel

private theorem ok_root_4_5_0_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.l suffix4947 = some suffix4971 := by decide +kernel

private theorem ok_root_4_5_0_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_0.r.r suffix4971 = some suffix5004 := by decide +kernel

private theorem ok_root_4_5_0_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.l suffix5004 = some suffix5028 := by decide +kernel

private theorem ok_root_4_5_0_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_0.r.r suffix5028 = some suffix5061 := by decide +kernel

private theorem ok_root_4_5_0_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.l suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_4_5_0_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_0.r.r suffix5062 = some suffix5093 := by decide +kernel

private theorem ok_root_4_5_0_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.l suffix5093 = some suffix5126 := by decide +kernel

private theorem ok_root_4_5_0_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_0.r.r suffix5126 = some suffix5159 := by decide +kernel

private theorem ok_root_4_5_0_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.l suffix5159 = some suffix5187 := by decide +kernel

private theorem ok_root_4_5_0_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_0.r.r suffix5187 = some suffix5220 := by decide +kernel

private theorem ok_root_4_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_0.r suffix4274 = some suffix5220 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.r T5_0.r suffix4275 = some suffix5220
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4795)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_4_5_0_b19_b0
            · exact ok_root_4_5_0_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
            · exact ok_root_4_5_0_b19_b2
            · exact ok_root_4_5_0_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_4_5_0_b19_b4
            · exact ok_root_4_5_0_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4502)
            · exact ok_root_4_5_0_b19_b6
            · exact ok_root_4_5_0_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_4_5_0_b19_b8
            · exact ok_root_4_5_0_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4630)
            · exact ok_root_4_5_0_b19_b10
            · exact ok_root_4_5_0_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4696)
            · exact ok_root_4_5_0_b19_b12
            · exact ok_root_4_5_0_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
            · exact ok_root_4_5_0_b19_b14
            · exact ok_root_4_5_0_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_4_5_0_b19_b16
            · exact ok_root_4_5_0_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_4_5_0_b19_b18
            · exact ok_root_4_5_0_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
            · exact ok_root_4_5_0_b19_b20
            · exact ok_root_4_5_0_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
            · exact ok_root_4_5_0_b19_b22
            · exact ok_root_4_5_0_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
            · exact ok_root_4_5_0_b19_b24
            · exact ok_root_4_5_0_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_4_5_0_b19_b26
            · exact ok_root_4_5_0_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
            · exact ok_root_4_5_0_b19_b28
            · exact ok_root_4_5_0_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5187)
            · exact ok_root_4_5_0_b19_b30
            · exact ok_root_4_5_0_b19_b31

private theorem ok_root_4_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.r T4_5.l T5_0.l suffix5220 = some suffix5230 := by decide +kernel

private theorem ok_root_4_5_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.l.l T5_0.r.l suffix5231 = some suffix5232 := by decide +kernel

private theorem ok_root_4_5_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.l.l T5_0.r.r suffix5232 = some suffix5254 := by decide +kernel

private theorem ok_root_4_5_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.l.r T5_0.r.l suffix5254 = some suffix5287 := by decide +kernel

private theorem ok_root_4_5_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.l.r T5_0.r.r suffix5287 = some suffix5320 := by decide +kernel

private theorem ok_root_4_5_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.l.l T5_0.r.l suffix5320 = some suffix5321 := by decide +kernel

private theorem ok_root_4_5_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.l.l T5_0.r.r suffix5321 = some suffix5322 := by decide +kernel

private theorem ok_root_4_5_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.l.r T5_0.r.l suffix5322 = some suffix5323 := by decide +kernel

private theorem ok_root_4_5_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.l.r T5_0.r.r suffix5323 = some suffix5324 := by decide +kernel

private theorem ok_root_4_5_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.l.l T5_0.r.l suffix5324 = some suffix5325 := by decide +kernel

private theorem ok_root_4_5_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.l.l T5_0.r.r suffix5325 = some suffix5326 := by decide +kernel

private theorem ok_root_4_5_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.l.r T5_0.r.l suffix5326 = some suffix5356 := by decide +kernel

private theorem ok_root_4_5_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.l.r T5_0.r.r suffix5356 = some suffix5389 := by decide +kernel

private theorem ok_root_4_5_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.l.l T5_0.r.l suffix5389 = some suffix5389 := by decide +kernel

private theorem ok_root_4_5_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.l.l T5_0.r.r suffix5389 = some suffix5390 := by decide +kernel

private theorem ok_root_4_5_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.l.r T5_0.r.l suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_4_5_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.l.r T5_0.r.r suffix5391 = some suffix5392 := by decide +kernel

private theorem ok_root_4_5_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.l.l T5_0.r.l suffix5392 = some suffix5412 := by decide +kernel

private theorem ok_root_4_5_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.l.l T5_0.r.r suffix5412 = some suffix5413 := by decide +kernel

private theorem ok_root_4_5_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.l.r T5_0.r.l suffix5413 = some suffix5445 := by decide +kernel

private theorem ok_root_4_5_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.l.r T5_0.r.r suffix5445 = some suffix5478 := by decide +kernel

private theorem ok_root_4_5_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.l.l T5_0.r.l suffix5478 = some suffix5479 := by decide +kernel

private theorem ok_root_4_5_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.l.l T5_0.r.r suffix5479 = some suffix5480 := by decide +kernel

private theorem ok_root_4_5_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.l.r T5_0.r.l suffix5480 = some suffix5481 := by decide +kernel

private theorem ok_root_4_5_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.l.r T5_0.r.r suffix5481 = some suffix5482 := by decide +kernel

private theorem ok_root_4_5_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.l.l T5_0.r.l suffix5482 = some suffix5494 := by decide +kernel

private theorem ok_root_4_5_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.l.l T5_0.r.r suffix5494 = some suffix5519 := by decide +kernel

private theorem ok_root_4_5_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.l.r T5_0.r.l suffix5519 = some suffix5550 := by decide +kernel

private theorem ok_root_4_5_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.l.r T5_0.r.r suffix5550 = some suffix5583 := by decide +kernel

private theorem ok_root_4_5_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.l.l T5_0.r.l suffix5583 = some suffix5584 := by decide +kernel

private theorem ok_root_4_5_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.l.l T5_0.r.r suffix5584 = some suffix5585 := by decide +kernel

private theorem ok_root_4_5_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.l.r T5_0.r.l suffix5585 = some suffix5586 := by decide +kernel

private theorem ok_root_4_5_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.l.r T5_0.r.r suffix5586 = some suffix5587 := by decide +kernel

private theorem ok_root_4_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.r T4_5.l T5_0.r suffix5230 = some suffix5587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.r T4_5.l T5_0.r suffix5231 = some suffix5587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5324)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
            · exact ok_root_4_5_0_b21_b0
            · exact ok_root_4_5_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5287)
            · exact ok_root_4_5_0_b21_b2
            · exact ok_root_4_5_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5321)
            · exact ok_root_4_5_0_b21_b4
            · exact ok_root_4_5_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
            · exact ok_root_4_5_0_b21_b6
            · exact ok_root_4_5_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5325)
            · exact ok_root_4_5_0_b21_b8
            · exact ok_root_4_5_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5356)
            · exact ok_root_4_5_0_b21_b10
            · exact ok_root_4_5_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5389)
            · exact ok_root_4_5_0_b21_b12
            · exact ok_root_4_5_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
            · exact ok_root_4_5_0_b21_b14
            · exact ok_root_4_5_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_4_5_0_b21_b16
            · exact ok_root_4_5_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5445)
            · exact ok_root_4_5_0_b21_b18
            · exact ok_root_4_5_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_4_5_0_b21_b20
            · exact ok_root_4_5_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
            · exact ok_root_4_5_0_b21_b22
            · exact ok_root_4_5_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5494)
            · exact ok_root_4_5_0_b21_b24
            · exact ok_root_4_5_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5550)
            · exact ok_root_4_5_0_b21_b26
            · exact ok_root_4_5_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5584)
            · exact ok_root_4_5_0_b21_b28
            · exact ok_root_4_5_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
            · exact ok_root_4_5_0_b21_b30
            · exact ok_root_4_5_0_b21_b31

private theorem ok_root_4_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.r T4_5.r T5_0.l suffix5587 = some suffix5597 := by decide +kernel

private theorem ok_root_4_5_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix5598 = some suffix5631 := by decide +kernel

private theorem ok_root_4_5_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix5631 = some suffix5664 := by decide +kernel

private theorem ok_root_4_5_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix5664 = some suffix5693 := by decide +kernel

private theorem ok_root_4_5_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix5693 = some suffix5726 := by decide +kernel

private theorem ok_root_4_5_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix5726 = some suffix5727 := by decide +kernel

private theorem ok_root_4_5_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_4_5_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix5728 = some suffix5729 := by decide +kernel

private theorem ok_root_4_5_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix5729 = some suffix5730 := by decide +kernel

private theorem ok_root_4_5_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix5730 = some suffix5763 := by decide +kernel

private theorem ok_root_4_5_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix5763 = some suffix5796 := by decide +kernel

private theorem ok_root_4_5_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix5796 = some suffix5829 := by decide +kernel

private theorem ok_root_4_5_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix5829 = some suffix5862 := by decide +kernel

private theorem ok_root_4_5_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix5862 = some suffix5863 := by decide +kernel

private theorem ok_root_4_5_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix5863 = some suffix5864 := by decide +kernel

private theorem ok_root_4_5_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix5864 = some suffix5865 := by decide +kernel

private theorem ok_root_4_5_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix5865 = some suffix5866 := by decide +kernel

private theorem ok_root_4_5_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.l suffix5866 = some suffix5898 := by decide +kernel

private theorem ok_root_4_5_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.l T5_0.r.r suffix5898 = some suffix5931 := by decide +kernel

private theorem ok_root_4_5_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.l suffix5931 = some suffix5947 := by decide +kernel

private theorem ok_root_4_5_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.r T5_0.r.r suffix5947 = some suffix5977 := by decide +kernel

private theorem ok_root_4_5_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.l suffix5977 = some suffix5978 := by decide +kernel

private theorem ok_root_4_5_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.l T5_0.r.r suffix5978 = some suffix5979 := by decide +kernel

private theorem ok_root_4_5_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.l suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_4_5_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.r T5_0.r.r suffix5980 = some suffix5981 := by decide +kernel

private theorem ok_root_4_5_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.l suffix5981 = some suffix6014 := by decide +kernel

private theorem ok_root_4_5_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.l T5_0.r.r suffix6014 = some suffix6047 := by decide +kernel

private theorem ok_root_4_5_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.l suffix6047 = some suffix6075 := by decide +kernel

private theorem ok_root_4_5_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.r T5_0.r.r suffix6075 = some suffix6108 := by decide +kernel

private theorem ok_root_4_5_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.l suffix6108 = some suffix6109 := by decide +kernel

private theorem ok_root_4_5_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.l T5_0.r.r suffix6109 = some suffix6110 := by decide +kernel

private theorem ok_root_4_5_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.l suffix6110 = some suffix6111 := by decide +kernel

private theorem ok_root_4_5_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.r T5_0.r.r suffix6111 = some suffix6112 := by decide +kernel

private theorem ok_root_4_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.r T4_5.r T5_0.r suffix5597 = some suffix6112 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.r T4_5.r T5_0.r suffix5598 = some suffix6112
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5866)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
            · exact ok_root_4_5_0_b23_b0
            · exact ok_root_4_5_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5693)
            · exact ok_root_4_5_0_b23_b2
            · exact ok_root_4_5_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
            · exact ok_root_4_5_0_b23_b4
            · exact ok_root_4_5_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5729)
            · exact ok_root_4_5_0_b23_b6
            · exact ok_root_4_5_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
            · exact ok_root_4_5_0_b23_b8
            · exact ok_root_4_5_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
            · exact ok_root_4_5_0_b23_b10
            · exact ok_root_4_5_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5863)
            · exact ok_root_4_5_0_b23_b12
            · exact ok_root_4_5_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5865)
            · exact ok_root_4_5_0_b23_b14
            · exact ok_root_4_5_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5898)
            · exact ok_root_4_5_0_b23_b16
            · exact ok_root_4_5_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
            · exact ok_root_4_5_0_b23_b18
            · exact ok_root_4_5_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
            · exact ok_root_4_5_0_b23_b20
            · exact ok_root_4_5_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_4_5_0_b23_b22
            · exact ok_root_4_5_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6014)
            · exact ok_root_4_5_0_b23_b24
            · exact ok_root_4_5_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
            · exact ok_root_4_5_0_b23_b26
            · exact ok_root_4_5_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
            · exact ok_root_4_5_0_b23_b28
            · exact ok_root_4_5_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6111)
            · exact ok_root_4_5_0_b23_b30
            · exact ok_root_4_5_0_b23_b31

private theorem ok_root_4_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.l T4_5.l T5_0.l suffix6112 = some suffix6113 := by decide +kernel

private theorem ok_root_4_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.l T4_5.l T5_0.r suffix6113 = some suffix6247 := by decide +kernel

private theorem ok_root_4_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_0.l suffix6247 = some suffix6248 := by decide +kernel

private theorem ok_root_4_5_0_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix6249 = some suffix6250 := by decide +kernel

private theorem ok_root_4_5_0_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix6250 = some suffix6283 := by decide +kernel

private theorem ok_root_4_5_0_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix6283 = some suffix6284 := by decide +kernel

private theorem ok_root_4_5_0_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix6284 = some suffix6317 := by decide +kernel

private theorem ok_root_4_5_0_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix6317 = some suffix6318 := by decide +kernel

private theorem ok_root_4_5_0_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix6318 = some suffix6351 := by decide +kernel

private theorem ok_root_4_5_0_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix6351 = some suffix6352 := by decide +kernel

private theorem ok_root_4_5_0_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix6352 = some suffix6385 := by decide +kernel

private theorem ok_root_4_5_0_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix6385 = some suffix6385 := by decide +kernel

private theorem ok_root_4_5_0_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix6385 = some suffix6386 := by decide +kernel

private theorem ok_root_4_5_0_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix6386 = some suffix6386 := by decide +kernel

private theorem ok_root_4_5_0_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix6386 = some suffix6387 := by decide +kernel

private theorem ok_root_4_5_0_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix6387 = some suffix6388 := by decide +kernel

private theorem ok_root_4_5_0_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_4_5_0_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix6389 = some suffix6390 := by decide +kernel

private theorem ok_root_4_5_0_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix6390 = some suffix6391 := by decide +kernel

private theorem ok_root_4_5_0_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.l T5_0.r.l suffix6391 = some suffix6392 := by decide +kernel

private theorem ok_root_4_5_0_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.l T5_0.r.r suffix6392 = some suffix6423 := by decide +kernel

private theorem ok_root_4_5_0_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.r T5_0.r.l suffix6423 = some suffix6424 := by decide +kernel

private theorem ok_root_4_5_0_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix6424 = some suffix6449 := by decide +kernel

private theorem ok_root_4_5_0_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix6449 = some suffix6450 := by decide +kernel

private theorem ok_root_4_5_0_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix6450 = some suffix6483 := by decide +kernel

private theorem ok_root_4_5_0_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix6483 = some suffix6484 := by decide +kernel

private theorem ok_root_4_5_0_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix6484 = some suffix6517 := by decide +kernel

private theorem ok_root_4_5_0_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix6517 = some suffix6517 := by decide +kernel

private theorem ok_root_4_5_0_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix6517 = some suffix6518 := by decide +kernel

private theorem ok_root_4_5_0_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix6518 = some suffix6518 := by decide +kernel

private theorem ok_root_4_5_0_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix6518 = some suffix6519 := by decide +kernel

private theorem ok_root_4_5_0_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix6519 = some suffix6520 := by decide +kernel

private theorem ok_root_4_5_0_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix6520 = some suffix6521 := by decide +kernel

private theorem ok_root_4_5_0_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix6521 = some suffix6522 := by decide +kernel

private theorem ok_root_4_5_0_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix6522 = some suffix6523 := by decide +kernel

private theorem ok_root_4_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_0.r suffix6248 = some suffix6523 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.l T4_5.r T5_0.r suffix6249 = some suffix6523
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
            · exact ok_root_4_5_0_b27_b0
            · exact ok_root_4_5_0_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6284)
            · exact ok_root_4_5_0_b27_b2
            · exact ok_root_4_5_0_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
            · exact ok_root_4_5_0_b27_b4
            · exact ok_root_4_5_0_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6352)
            · exact ok_root_4_5_0_b27_b6
            · exact ok_root_4_5_0_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
            · exact ok_root_4_5_0_b27_b8
            · exact ok_root_4_5_0_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
            · exact ok_root_4_5_0_b27_b10
            · exact ok_root_4_5_0_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
            · exact ok_root_4_5_0_b27_b12
            · exact ok_root_4_5_0_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
            · exact ok_root_4_5_0_b27_b14
            · exact ok_root_4_5_0_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
            · exact ok_root_4_5_0_b27_b16
            · exact ok_root_4_5_0_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6424)
            · exact ok_root_4_5_0_b27_b18
            · exact ok_root_4_5_0_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
            · exact ok_root_4_5_0_b27_b20
            · exact ok_root_4_5_0_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6484)
            · exact ok_root_4_5_0_b27_b22
            · exact ok_root_4_5_0_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6517)
            · exact ok_root_4_5_0_b27_b24
            · exact ok_root_4_5_0_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6518)
            · exact ok_root_4_5_0_b27_b26
            · exact ok_root_4_5_0_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6520)
            · exact ok_root_4_5_0_b27_b28
            · exact ok_root_4_5_0_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
            · exact ok_root_4_5_0_b27_b30
            · exact ok_root_4_5_0_b27_b31

private theorem ok_root_4_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_0.l suffix6523 = some suffix6524 := by decide +kernel

private theorem ok_root_4_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_0.r suffix6524 = some suffix6599 := by decide +kernel

private theorem ok_root_4_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_0.l suffix6599 = some suffix6600 := by decide +kernel

private theorem ok_root_4_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_0.r suffix6600 = some suffix6757 := by decide +kernel

private theorem ok_root_4_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_0.v) T1_2 T2_11 T3_4 T4_5 T5_0 suffix795 = some suffix6757 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_11 T3_4 T4_5 T5_0 suffix796 = some suffix6757
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_4_5_0_b0
            · exact ok_root_4_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
            · exact ok_root_4_5_0_b2
            · exact ok_root_4_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2500)
            · exact ok_root_4_5_0_b4
            · exact ok_root_4_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2630)
            · exact ok_root_4_5_0_b6
            · exact ok_root_4_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_4_5_0_b8
            · exact ok_root_4_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_4_5_0_b10
            · exact ok_root_4_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_4_5_0_b12
            · exact ok_root_4_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
            · exact ok_root_4_5_0_b14
            · exact ok_root_4_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6112)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
            · exact ok_root_4_5_0_b16
            · exact ok_root_4_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4274)
            · exact ok_root_4_5_0_b18
            · exact ok_root_4_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
            · exact ok_root_4_5_0_b20
            · exact ok_root_4_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5597)
            · exact ok_root_4_5_0_b22
            · exact ok_root_4_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6113)
            · exact ok_root_4_5_0_b24
            · exact ok_root_4_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6248)
            · exact ok_root_4_5_0_b26
            · exact ok_root_4_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
            · exact ok_root_4_5_0_b28
            · exact ok_root_4_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6600)
            · exact ok_root_4_5_0_b30
            · exact ok_root_4_5_0_b31

private theorem ok_root_4_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_1.l suffix6758 = some suffix6857 := by decide +kernel

private theorem ok_root_4_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_5.l T5_1.r suffix6857 = some suffix6858 := by decide +kernel

private theorem ok_root_4_5_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_4_5_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix6860 = some suffix6860 := by decide +kernel

private theorem ok_root_4_5_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix6860 = some suffix6861 := by decide +kernel

private theorem ok_root_4_5_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix6861 = some suffix6861 := by decide +kernel

private theorem ok_root_4_5_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix6861 = some suffix6868 := by decide +kernel

private theorem ok_root_4_5_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix6868 = some suffix6868 := by decide +kernel

private theorem ok_root_4_5_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix6868 = some suffix6874 := by decide +kernel

private theorem ok_root_4_5_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix6874 = some suffix6874 := by decide +kernel

private theorem ok_root_4_5_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix6874 = some suffix6893 := by decide +kernel

private theorem ok_root_4_5_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix6893 = some suffix6894 := by decide +kernel

private theorem ok_root_4_5_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix6894 = some suffix6907 := by decide +kernel

private theorem ok_root_4_5_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix6907 = some suffix6908 := by decide +kernel

private theorem ok_root_4_5_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix6908 = some suffix6925 := by decide +kernel

private theorem ok_root_4_5_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix6925 = some suffix6926 := by decide +kernel

private theorem ok_root_4_5_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix6926 = some suffix6947 := by decide +kernel

private theorem ok_root_4_5_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix6947 = some suffix6948 := by decide +kernel

private theorem ok_root_4_5_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_4_5_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix6949 = some suffix6950 := by decide +kernel

private theorem ok_root_4_5_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_4_5_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix6951 = some suffix6952 := by decide +kernel

private theorem ok_root_4_5_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix6952 = some suffix6983 := by decide +kernel

private theorem ok_root_4_5_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix6983 = some suffix6984 := by decide +kernel

private theorem ok_root_4_5_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix6984 = some suffix7011 := by decide +kernel

private theorem ok_root_4_5_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_4_5_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7012 = some suffix7045 := by decide +kernel

private theorem ok_root_4_5_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7045 = some suffix7046 := by decide +kernel

private theorem ok_root_4_5_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7046 = some suffix7078 := by decide +kernel

private theorem ok_root_4_5_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7078 = some suffix7079 := by decide +kernel

private theorem ok_root_4_5_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7079 = some suffix7112 := by decide +kernel

private theorem ok_root_4_5_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7112 = some suffix7131 := by decide +kernel

private theorem ok_root_4_5_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7131 = some suffix7164 := by decide +kernel

private theorem ok_root_4_5_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7164 = some suffix7184 := by decide +kernel

private theorem ok_root_4_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.l suffix6858 = some suffix7184 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.l suffix6859 = some suffix7184
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_4_5_1_b2_b0
            · exact ok_root_4_5_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
            · exact ok_root_4_5_1_b2_b2
            · exact ok_root_4_5_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_4_5_1_b2_b4
            · exact ok_root_4_5_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6874)
            · exact ok_root_4_5_1_b2_b6
            · exact ok_root_4_5_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_4_5_1_b2_b8
            · exact ok_root_4_5_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6907)
            · exact ok_root_4_5_1_b2_b10
            · exact ok_root_4_5_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_4_5_1_b2_b12
            · exact ok_root_4_5_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
            · exact ok_root_4_5_1_b2_b14
            · exact ok_root_4_5_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
            · exact ok_root_4_5_1_b2_b16
            · exact ok_root_4_5_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_4_5_1_b2_b18
            · exact ok_root_4_5_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_4_5_1_b2_b20
            · exact ok_root_4_5_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
            · exact ok_root_4_5_1_b2_b22
            · exact ok_root_4_5_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
            · exact ok_root_4_5_1_b2_b24
            · exact ok_root_4_5_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7078)
            · exact ok_root_4_5_1_b2_b26
            · exact ok_root_4_5_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7112)
            · exact ok_root_4_5_1_b2_b28
            · exact ok_root_4_5_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_4_5_1_b2_b30
            · exact ok_root_4_5_1_b2_b31

private theorem ok_root_4_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_5.r T5_1.r suffix7184 = some suffix7185 := by decide +kernel

private theorem ok_root_4_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.l suffix7185 = some suffix7200 := by decide +kernel

private theorem ok_root_4_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.l T5_1.r suffix7200 = some suffix7200 := by decide +kernel

private theorem ok_root_4_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.l suffix7200 = some suffix7330 := by decide +kernel

private theorem ok_root_4_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_5.r T5_1.r suffix7330 = some suffix7331 := by decide +kernel

private theorem ok_root_4_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.l suffix7331 = some suffix7366 := by decide +kernel

private theorem ok_root_4_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.l T5_1.r suffix7366 = some suffix7367 := by decide +kernel

private theorem ok_root_4_5_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix7368 = some suffix7369 := by decide +kernel

private theorem ok_root_4_5_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix7369 = some suffix7370 := by decide +kernel

private theorem ok_root_4_5_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix7370 = some suffix7371 := by decide +kernel

private theorem ok_root_4_5_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix7371 = some suffix7372 := by decide +kernel

private theorem ok_root_4_5_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix7372 = some suffix7381 := by decide +kernel

private theorem ok_root_4_5_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix7381 = some suffix7382 := by decide +kernel

private theorem ok_root_4_5_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix7382 = some suffix7400 := by decide +kernel

private theorem ok_root_4_5_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7400 = some suffix7401 := by decide +kernel

private theorem ok_root_4_5_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7401 = some suffix7401 := by decide +kernel

private theorem ok_root_4_5_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7401 = some suffix7401 := by decide +kernel

private theorem ok_root_4_5_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7401 = some suffix7402 := by decide +kernel

private theorem ok_root_4_5_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7402 = some suffix7402 := by decide +kernel

private theorem ok_root_4_5_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7402 = some suffix7402 := by decide +kernel

private theorem ok_root_4_5_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7402 = some suffix7402 := by decide +kernel

private theorem ok_root_4_5_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7402 = some suffix7403 := by decide +kernel

private theorem ok_root_4_5_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7403 = some suffix7404 := by decide +kernel

private theorem ok_root_4_5_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix7404 = some suffix7436 := by decide +kernel

private theorem ok_root_4_5_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix7436 = some suffix7451 := by decide +kernel

private theorem ok_root_4_5_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix7451 = some suffix7484 := by decide +kernel

private theorem ok_root_4_5_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix7484 = some suffix7505 := by decide +kernel

private theorem ok_root_4_5_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix7505 = some suffix7538 := by decide +kernel

private theorem ok_root_4_5_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix7538 = some suffix7559 := by decide +kernel

private theorem ok_root_4_5_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix7559 = some suffix7592 := by decide +kernel

private theorem ok_root_4_5_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix7592 = some suffix7617 := by decide +kernel

private theorem ok_root_4_5_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix7617 = some suffix7618 := by decide +kernel

private theorem ok_root_4_5_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix7618 = some suffix7620 := by decide +kernel

private theorem ok_root_4_5_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix7620 = some suffix7621 := by decide +kernel

private theorem ok_root_4_5_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix7621 = some suffix7628 := by decide +kernel

private theorem ok_root_4_5_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix7628 = some suffix7641 := by decide +kernel

private theorem ok_root_4_5_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix7641 = some suffix7644 := by decide +kernel

private theorem ok_root_4_5_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix7644 = some suffix7669 := by decide +kernel

private theorem ok_root_4_5_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.l.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix7669 = some suffix7688 := by decide +kernel

private theorem ok_root_4_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.l suffix7367 = some suffix7688 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.l suffix7368 = some suffix7688
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
            · exact ok_root_4_5_1_b10_b0
            · exact ok_root_4_5_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_4_5_1_b10_b2
            · exact ok_root_4_5_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7381)
            · exact ok_root_4_5_1_b10_b4
            · exact ok_root_4_5_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7400)
            · exact ok_root_4_5_1_b10_b6
            · exact ok_root_4_5_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7401)
            · exact ok_root_4_5_1_b10_b8
            · exact ok_root_4_5_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_4_5_1_b10_b10
            · exact ok_root_4_5_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_4_5_1_b10_b12
            · exact ok_root_4_5_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
            · exact ok_root_4_5_1_b10_b14
            · exact ok_root_4_5_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
            · exact ok_root_4_5_1_b10_b16
            · exact ok_root_4_5_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7484)
            · exact ok_root_4_5_1_b10_b18
            · exact ok_root_4_5_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7538)
            · exact ok_root_4_5_1_b10_b20
            · exact ok_root_4_5_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7592)
            · exact ok_root_4_5_1_b10_b22
            · exact ok_root_4_5_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7618)
            · exact ok_root_4_5_1_b10_b24
            · exact ok_root_4_5_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7621)
            · exact ok_root_4_5_1_b10_b26
            · exact ok_root_4_5_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7641)
            · exact ok_root_4_5_1_b10_b28
            · exact ok_root_4_5_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
            · exact ok_root_4_5_1_b10_b30
            · exact ok_root_4_5_1_b10_b31

private theorem ok_root_4_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_5.r T5_1.r suffix7688 = some suffix7695 := by decide +kernel

private theorem ok_root_4_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.l suffix7695 = some suffix7704 := by decide +kernel

private theorem ok_root_4_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.l T5_1.r suffix7704 = some suffix7704 := by decide +kernel

private theorem ok_root_4_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.l suffix7704 = some suffix7833 := by decide +kernel

private theorem ok_root_4_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_5.r T5_1.r suffix7833 = some suffix7836 := by decide +kernel

private theorem ok_root_4_5_1_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l suffix7837 = some suffix7838 := by decide +kernel

private theorem ok_root_4_5_1_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r suffix7838 = some suffix7839 := by decide +kernel

private theorem ok_root_4_5_1_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l suffix7839 = some suffix7840 := by decide +kernel

private theorem ok_root_4_5_1_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r suffix7840 = some suffix7841 := by decide +kernel

private theorem ok_root_4_5_1_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l suffix7841 = some suffix7842 := by decide +kernel

private theorem ok_root_4_5_1_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r suffix7842 = some suffix7843 := by decide +kernel

private theorem ok_root_4_5_1_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l suffix7843 = some suffix7876 := by decide +kernel

private theorem ok_root_4_5_1_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r suffix7876 = some suffix7877 := by decide +kernel

private theorem ok_root_4_5_1_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l suffix7877 = some suffix7878 := by decide +kernel

private theorem ok_root_4_5_1_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r suffix7878 = some suffix7879 := by decide +kernel

private theorem ok_root_4_5_1_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l suffix7879 = some suffix7912 := by decide +kernel

private theorem ok_root_4_5_1_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r suffix7912 = some suffix7913 := by decide +kernel

private theorem ok_root_4_5_1_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l suffix7913 = some suffix7934 := by decide +kernel

private theorem ok_root_4_5_1_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r suffix7934 = some suffix7935 := by decide +kernel

private theorem ok_root_4_5_1_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l suffix7935 = some suffix7968 := by decide +kernel

private theorem ok_root_4_5_1_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r suffix7968 = some suffix7991 := by decide +kernel

private theorem ok_root_4_5_1_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.l suffix7991 = some suffix7992 := by decide +kernel

private theorem ok_root_4_5_1_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.l T5_1.l.r suffix7992 = some suffix7992 := by decide +kernel

private theorem ok_root_4_5_1_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.l suffix7992 = some suffix7993 := by decide +kernel

private theorem ok_root_4_5_1_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.l.r T5_1.l.r suffix7993 = some suffix7994 := by decide +kernel

private theorem ok_root_4_5_1_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.l suffix7994 = some suffix7995 := by decide +kernel

private theorem ok_root_4_5_1_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.l T5_1.l.r suffix7995 = some suffix7996 := by decide +kernel

private theorem ok_root_4_5_1_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.l suffix7996 = some suffix8023 := by decide +kernel

private theorem ok_root_4_5_1_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.l.r T5_1.l.r suffix8023 = some suffix8024 := by decide +kernel

private theorem ok_root_4_5_1_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.l suffix8024 = some suffix8025 := by decide +kernel

private theorem ok_root_4_5_1_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.l T5_1.l.r suffix8025 = some suffix8026 := by decide +kernel

private theorem ok_root_4_5_1_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.l suffix8026 = some suffix8058 := by decide +kernel

private theorem ok_root_4_5_1_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.l.r T5_1.l.r suffix8058 = some suffix8059 := by decide +kernel

private theorem ok_root_4_5_1_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.l suffix8059 = some suffix8083 := by decide +kernel

private theorem ok_root_4_5_1_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.l T5_1.l.r suffix8083 = some suffix8084 := by decide +kernel

private theorem ok_root_4_5_1_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.l suffix8084 = some suffix8117 := by decide +kernel

private theorem ok_root_4_5_1_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.l.r T5_1.l.r suffix8117 = some suffix8146 := by decide +kernel

private theorem ok_root_4_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.l suffix7836 = some suffix8146 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.l suffix7837 = some suffix8146
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
            · exact ok_root_4_5_1_b16_b0
            · exact ok_root_4_5_1_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
            · exact ok_root_4_5_1_b16_b2
            · exact ok_root_4_5_1_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_4_5_1_b16_b4
            · exact ok_root_4_5_1_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
            · exact ok_root_4_5_1_b16_b6
            · exact ok_root_4_5_1_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7878)
            · exact ok_root_4_5_1_b16_b8
            · exact ok_root_4_5_1_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
            · exact ok_root_4_5_1_b16_b10
            · exact ok_root_4_5_1_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7934)
            · exact ok_root_4_5_1_b16_b12
            · exact ok_root_4_5_1_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_4_5_1_b16_b14
            · exact ok_root_4_5_1_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8024)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7992)
            · exact ok_root_4_5_1_b16_b16
            · exact ok_root_4_5_1_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7993)
            · exact ok_root_4_5_1_b16_b18
            · exact ok_root_4_5_1_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
            · exact ok_root_4_5_1_b16_b20
            · exact ok_root_4_5_1_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8023)
            · exact ok_root_4_5_1_b16_b22
            · exact ok_root_4_5_1_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_4_5_1_b16_b24
            · exact ok_root_4_5_1_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8058)
            · exact ok_root_4_5_1_b16_b26
            · exact ok_root_4_5_1_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_4_5_1_b16_b28
            · exact ok_root_4_5_1_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
            · exact ok_root_4_5_1_b16_b30
            · exact ok_root_4_5_1_b16_b31

private theorem ok_root_4_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_5.l T5_1.r suffix8146 = some suffix8151 := by decide +kernel

private theorem ok_root_4_5_1_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix8152 = some suffix8153 := by decide +kernel

private theorem ok_root_4_5_1_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix8153 = some suffix8154 := by decide +kernel

private theorem ok_root_4_5_1_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix8154 = some suffix8155 := by decide +kernel

private theorem ok_root_4_5_1_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix8155 = some suffix8156 := by decide +kernel

private theorem ok_root_4_5_1_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix8156 = some suffix8189 := by decide +kernel

private theorem ok_root_4_5_1_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix8189 = some suffix8190 := by decide +kernel

private theorem ok_root_4_5_1_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix8190 = some suffix8223 := by decide +kernel

private theorem ok_root_4_5_1_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix8223 = some suffix8224 := by decide +kernel

private theorem ok_root_4_5_1_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix8224 = some suffix8257 := by decide +kernel

private theorem ok_root_4_5_1_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix8257 = some suffix8287 := by decide +kernel

private theorem ok_root_4_5_1_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix8287 = some suffix8320 := by decide +kernel

private theorem ok_root_4_5_1_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix8320 = some suffix8348 := by decide +kernel

private theorem ok_root_4_5_1_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix8348 = some suffix8381 := by decide +kernel

private theorem ok_root_4_5_1_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix8381 = some suffix8414 := by decide +kernel

private theorem ok_root_4_5_1_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix8414 = some suffix8447 := by decide +kernel

private theorem ok_root_4_5_1_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix8447 = some suffix8480 := by decide +kernel

private theorem ok_root_4_5_1_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.l suffix8480 = some suffix8481 := by decide +kernel

private theorem ok_root_4_5_1_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.l T5_1.l.r suffix8481 = some suffix8482 := by decide +kernel

private theorem ok_root_4_5_1_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.l suffix8482 = some suffix8483 := by decide +kernel

private theorem ok_root_4_5_1_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.l T4_5.r.r T5_1.l.r suffix8483 = some suffix8484 := by decide +kernel

private theorem ok_root_4_5_1_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.l suffix8484 = some suffix8517 := by decide +kernel

private theorem ok_root_4_5_1_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.l T5_1.l.r suffix8517 = some suffix8518 := by decide +kernel

private theorem ok_root_4_5_1_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.l suffix8518 = some suffix8550 := by decide +kernel

private theorem ok_root_4_5_1_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.l.r T4_5.r.r T5_1.l.r suffix8550 = some suffix8551 := by decide +kernel

private theorem ok_root_4_5_1_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.l suffix8551 = some suffix8584 := by decide +kernel

private theorem ok_root_4_5_1_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.l T5_1.l.r suffix8584 = some suffix8585 := by decide +kernel

private theorem ok_root_4_5_1_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.l suffix8585 = some suffix8618 := by decide +kernel

private theorem ok_root_4_5_1_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.l T4_5.r.r T5_1.l.r suffix8618 = some suffix8619 := by decide +kernel

private theorem ok_root_4_5_1_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.l suffix8619 = some suffix8652 := by decide +kernel

private theorem ok_root_4_5_1_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.l T5_1.l.r suffix8652 = some suffix8685 := by decide +kernel

private theorem ok_root_4_5_1_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.l suffix8685 = some suffix8718 := by decide +kernel

private theorem ok_root_4_5_1_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.l.r T4_5.r.r T5_1.l.r suffix8718 = some suffix8751 := by decide +kernel

private theorem ok_root_4_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_1.l suffix8151 = some suffix8751 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.l T4_5.r T5_1.l suffix8152 = some suffix8751
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
            · exact ok_root_4_5_1_b18_b0
            · exact ok_root_4_5_1_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8155)
            · exact ok_root_4_5_1_b18_b2
            · exact ok_root_4_5_1_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
            · exact ok_root_4_5_1_b18_b4
            · exact ok_root_4_5_1_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
            · exact ok_root_4_5_1_b18_b6
            · exact ok_root_4_5_1_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8257)
            · exact ok_root_4_5_1_b18_b8
            · exact ok_root_4_5_1_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8320)
            · exact ok_root_4_5_1_b18_b10
            · exact ok_root_4_5_1_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
            · exact ok_root_4_5_1_b18_b12
            · exact ok_root_4_5_1_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
            · exact ok_root_4_5_1_b18_b14
            · exact ok_root_4_5_1_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8481)
            · exact ok_root_4_5_1_b18_b16
            · exact ok_root_4_5_1_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
            · exact ok_root_4_5_1_b18_b18
            · exact ok_root_4_5_1_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8517)
            · exact ok_root_4_5_1_b18_b20
            · exact ok_root_4_5_1_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8550)
            · exact ok_root_4_5_1_b18_b22
            · exact ok_root_4_5_1_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8584)
            · exact ok_root_4_5_1_b18_b24
            · exact ok_root_4_5_1_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
            · exact ok_root_4_5_1_b18_b26
            · exact ok_root_4_5_1_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8652)
            · exact ok_root_4_5_1_b18_b28
            · exact ok_root_4_5_1_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
            · exact ok_root_4_5_1_b18_b30
            · exact ok_root_4_5_1_b18_b31

private theorem ok_root_4_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_5.r T5_1.r suffix8751 = some suffix8760 := by decide +kernel

private theorem ok_root_4_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.r T4_5.l T5_1.l suffix8760 = some suffix8896 := by decide +kernel

private theorem ok_root_4_5_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.r T4_5.l T5_1.r suffix8896 = some suffix8897 := by decide +kernel

private theorem ok_root_4_5_1_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.l T5_1.l.l suffix8898 = some suffix8929 := by decide +kernel

private theorem ok_root_4_5_1_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.l T5_1.l.r suffix8929 = some suffix8930 := by decide +kernel

private theorem ok_root_4_5_1_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.r T5_1.l.l suffix8930 = some suffix8960 := by decide +kernel

private theorem ok_root_4_5_1_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.r.l T4_5.r.r T5_1.l.r suffix8960 = some suffix8961 := by decide +kernel

private theorem ok_root_4_5_1_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.l T5_1.l.l suffix8961 = some suffix8962 := by decide +kernel

private theorem ok_root_4_5_1_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.l T5_1.l.r suffix8962 = some suffix8962 := by decide +kernel

private theorem ok_root_4_5_1_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.r T5_1.l.l suffix8962 = some suffix8963 := by decide +kernel

private theorem ok_root_4_5_1_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.l T3_4.r.r T4_5.r.r T5_1.l.r suffix8963 = some suffix8963 := by decide +kernel

private theorem ok_root_4_5_1_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.l T5_1.l.l suffix8963 = some suffix8996 := by decide +kernel

private theorem ok_root_4_5_1_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.l T5_1.l.r suffix8996 = some suffix9024 := by decide +kernel

private theorem ok_root_4_5_1_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.r T5_1.l.l suffix9024 = some suffix9057 := by decide +kernel

private theorem ok_root_4_5_1_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.r.l T4_5.r.r T5_1.l.r suffix9057 = some suffix9088 := by decide +kernel

private theorem ok_root_4_5_1_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.l T5_1.l.l suffix9088 = some suffix9089 := by decide +kernel

private theorem ok_root_4_5_1_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.l T5_1.l.r suffix9089 = some suffix9090 := by decide +kernel

private theorem ok_root_4_5_1_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.r T5_1.l.l suffix9090 = some suffix9091 := by decide +kernel

private theorem ok_root_4_5_1_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.l.r T3_4.r.r T4_5.r.r T5_1.l.r suffix9091 = some suffix9092 := by decide +kernel

private theorem ok_root_4_5_1_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.l T5_1.l.l suffix9092 = some suffix9125 := by decide +kernel

private theorem ok_root_4_5_1_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.l T5_1.l.r suffix9125 = some suffix9126 := by decide +kernel

private theorem ok_root_4_5_1_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.r T5_1.l.l suffix9126 = some suffix9157 := by decide +kernel

private theorem ok_root_4_5_1_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.r.l T4_5.r.r T5_1.l.r suffix9157 = some suffix9158 := by decide +kernel

private theorem ok_root_4_5_1_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.l T5_1.l.l suffix9158 = some suffix9159 := by decide +kernel

private theorem ok_root_4_5_1_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.l T5_1.l.r suffix9159 = some suffix9160 := by decide +kernel

private theorem ok_root_4_5_1_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.r T5_1.l.l suffix9160 = some suffix9161 := by decide +kernel

private theorem ok_root_4_5_1_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.l T3_4.r.r T4_5.r.r T5_1.l.r suffix9161 = some suffix9162 := by decide +kernel

private theorem ok_root_4_5_1_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.l T5_1.l.l suffix9162 = some suffix9195 := by decide +kernel

private theorem ok_root_4_5_1_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.l T5_1.l.r suffix9195 = some suffix9228 := by decide +kernel

private theorem ok_root_4_5_1_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.r T5_1.l.l suffix9228 = some suffix9261 := by decide +kernel

private theorem ok_root_4_5_1_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.r.l T4_5.r.r T5_1.l.r suffix9261 = some suffix9294 := by decide +kernel

private theorem ok_root_4_5_1_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.l T5_1.l.l suffix9294 = some suffix9295 := by decide +kernel

private theorem ok_root_4_5_1_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.l T5_1.l.r suffix9295 = some suffix9296 := by decide +kernel

private theorem ok_root_4_5_1_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.r T5_1.l.l suffix9296 = some suffix9297 := by decide +kernel

private theorem ok_root_4_5_1_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.l.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.l.r T3_4.r.r T4_5.r.r T5_1.l.r suffix9297 = some suffix9298 := by decide +kernel

private theorem ok_root_4_5_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.r T4_5.r T5_1.l suffix8897 = some suffix9298 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.l T3_4.r T4_5.r T5_1.l suffix8898 = some suffix9298
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9092)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8929)
            · exact ok_root_4_5_1_b22_b0
            · exact ok_root_4_5_1_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
            · exact ok_root_4_5_1_b22_b2
            · exact ok_root_4_5_1_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
            · exact ok_root_4_5_1_b22_b4
            · exact ok_root_4_5_1_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
            · exact ok_root_4_5_1_b22_b6
            · exact ok_root_4_5_1_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
            · exact ok_root_4_5_1_b22_b8
            · exact ok_root_4_5_1_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9057)
            · exact ok_root_4_5_1_b22_b10
            · exact ok_root_4_5_1_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_4_5_1_b22_b12
            · exact ok_root_4_5_1_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
            · exact ok_root_4_5_1_b22_b14
            · exact ok_root_4_5_1_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_4_5_1_b22_b16
            · exact ok_root_4_5_1_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_4_5_1_b22_b18
            · exact ok_root_4_5_1_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9159)
            · exact ok_root_4_5_1_b22_b20
            · exact ok_root_4_5_1_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9161)
            · exact ok_root_4_5_1_b22_b22
            · exact ok_root_4_5_1_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9195)
            · exact ok_root_4_5_1_b22_b24
            · exact ok_root_4_5_1_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9261)
            · exact ok_root_4_5_1_b22_b26
            · exact ok_root_4_5_1_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9295)
            · exact ok_root_4_5_1_b22_b28
            · exact ok_root_4_5_1_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9297)
            · exact ok_root_4_5_1_b22_b30
            · exact ok_root_4_5_1_b22_b31

private theorem ok_root_4_5_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.r T4_5.r T5_1.r suffix9298 = some suffix9305 := by decide +kernel

private theorem ok_root_4_5_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.l T4_5.l T5_1.l suffix9305 = some suffix9542 := by decide +kernel

private theorem ok_root_4_5_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_5.l T5_1.r suffix9542 = some suffix9548 := by decide +kernel

private theorem ok_root_4_5_1_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix9549 = some suffix9582 := by decide +kernel

private theorem ok_root_4_5_1_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix9582 = some suffix9612 := by decide +kernel

private theorem ok_root_4_5_1_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix9612 = some suffix9645 := by decide +kernel

private theorem ok_root_4_5_1_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix9645 = some suffix9678 := by decide +kernel

private theorem ok_root_4_5_1_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix9678 = some suffix9711 := by decide +kernel

private theorem ok_root_4_5_1_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix9711 = some suffix9744 := by decide +kernel

private theorem ok_root_4_5_1_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix9744 = some suffix9777 := by decide +kernel

private theorem ok_root_4_5_1_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix9777 = some suffix9810 := by decide +kernel

private theorem ok_root_4_5_1_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix9810 = some suffix9827 := by decide +kernel

private theorem ok_root_4_5_1_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix9827 = some suffix9835 := by decide +kernel

private theorem ok_root_4_5_1_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix9835 = some suffix9861 := by decide +kernel

private theorem ok_root_4_5_1_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix9861 = some suffix9888 := by decide +kernel

private theorem ok_root_4_5_1_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix9888 = some suffix9917 := by decide +kernel

private theorem ok_root_4_5_1_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix9917 = some suffix9943 := by decide +kernel

private theorem ok_root_4_5_1_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix9943 = some suffix9976 := by decide +kernel

private theorem ok_root_4_5_1_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix9976 = some suffix10009 := by decide +kernel

private theorem ok_root_4_5_1_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix10009 = some suffix10042 := by decide +kernel

private theorem ok_root_4_5_1_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix10042 = some suffix10075 := by decide +kernel

private theorem ok_root_4_5_1_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix10075 = some suffix10108 := by decide +kernel

private theorem ok_root_4_5_1_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix10108 = some suffix10141 := by decide +kernel

private theorem ok_root_4_5_1_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.l suffix10141 = some suffix10174 := by decide +kernel

private theorem ok_root_4_5_1_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.l T5_1.l.r suffix10174 = some suffix10207 := by decide +kernel

private theorem ok_root_4_5_1_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.l suffix10207 = some suffix10240 := by decide +kernel

private theorem ok_root_4_5_1_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_5.r.r T5_1.l.r suffix10240 = some suffix10273 := by decide +kernel

private theorem ok_root_4_5_1_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.l suffix10273 = some suffix10294 := by decide +kernel

private theorem ok_root_4_5_1_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.l T5_1.l.r suffix10294 = some suffix10313 := by decide +kernel

private theorem ok_root_4_5_1_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.l suffix10313 = some suffix10314 := by decide +kernel

private theorem ok_root_4_5_1_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_5.r.r T5_1.l.r suffix10314 = some suffix10342 := by decide +kernel

private theorem ok_root_4_5_1_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.l suffix10342 = some suffix10375 := by decide +kernel

private theorem ok_root_4_5_1_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.l T5_1.l.r suffix10375 = some suffix10408 := by decide +kernel

private theorem ok_root_4_5_1_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.l suffix10408 = some suffix10441 := by decide +kernel

private theorem ok_root_4_5_1_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_5.r.r T5_1.l.r suffix10441 = some suffix10474 := by decide +kernel

private theorem ok_root_4_5_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.l suffix9548 = some suffix10474 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.l suffix9549 = some suffix10474
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
            · exact ok_root_4_5_1_b26_b0
            · exact ok_root_4_5_1_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
            · exact ok_root_4_5_1_b26_b2
            · exact ok_root_4_5_1_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9711)
            · exact ok_root_4_5_1_b26_b4
            · exact ok_root_4_5_1_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
            · exact ok_root_4_5_1_b26_b6
            · exact ok_root_4_5_1_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9888)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9827)
            · exact ok_root_4_5_1_b26_b8
            · exact ok_root_4_5_1_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9861)
            · exact ok_root_4_5_1_b26_b10
            · exact ok_root_4_5_1_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_4_5_1_b26_b12
            · exact ok_root_4_5_1_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_4_5_1_b26_b14
            · exact ok_root_4_5_1_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
            · exact ok_root_4_5_1_b26_b16
            · exact ok_root_4_5_1_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
            · exact ok_root_4_5_1_b26_b18
            · exact ok_root_4_5_1_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_4_5_1_b26_b20
            · exact ok_root_4_5_1_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_4_5_1_b26_b22
            · exact ok_root_4_5_1_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
            · exact ok_root_4_5_1_b26_b24
            · exact ok_root_4_5_1_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_4_5_1_b26_b26
            · exact ok_root_4_5_1_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10375)
            · exact ok_root_4_5_1_b26_b28
            · exact ok_root_4_5_1_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10441)
            · exact ok_root_4_5_1_b26_b30
            · exact ok_root_4_5_1_b26_b31

private theorem ok_root_4_5_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_5.r T5_1.r suffix10474 = some suffix10707 := by decide +kernel

private theorem ok_root_4_5_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.l suffix10707 = some suffix10826 := by decide +kernel

private theorem ok_root_4_5_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.l T5_1.r suffix10826 = some suffix10829 := by decide +kernel

private theorem ok_root_4_5_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix10830 = some suffix10863 := by decide +kernel

private theorem ok_root_4_5_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix10863 = some suffix10893 := by decide +kernel

private theorem ok_root_4_5_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix10893 = some suffix10926 := by decide +kernel

private theorem ok_root_4_5_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix10926 = some suffix10959 := by decide +kernel

private theorem ok_root_4_5_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix10959 = some suffix10960 := by decide +kernel

private theorem ok_root_4_5_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix10960 = some suffix10961 := by decide +kernel

private theorem ok_root_4_5_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix10961 = some suffix10962 := by decide +kernel

private theorem ok_root_4_5_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix10962 = some suffix10963 := by decide +kernel

private theorem ok_root_4_5_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix10963 = some suffix10989 := by decide +kernel

private theorem ok_root_4_5_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix10989 = some suffix11006 := by decide +kernel

private theorem ok_root_4_5_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix11006 = some suffix11039 := by decide +kernel

private theorem ok_root_4_5_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix11039 = some suffix11069 := by decide +kernel

private theorem ok_root_4_5_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix11069 = some suffix11070 := by decide +kernel

private theorem ok_root_4_5_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix11070 = some suffix11071 := by decide +kernel

private theorem ok_root_4_5_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix11071 = some suffix11072 := by decide +kernel

private theorem ok_root_4_5_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix11072 = some suffix11073 := by decide +kernel

private theorem ok_root_4_5_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.l suffix11073 = some suffix11106 := by decide +kernel

private theorem ok_root_4_5_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.l T5_1.l.r suffix11106 = some suffix11139 := by decide +kernel

private theorem ok_root_4_5_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.l suffix11139 = some suffix11172 := by decide +kernel

private theorem ok_root_4_5_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_5.r.r T5_1.l.r suffix11172 = some suffix11205 := by decide +kernel

private theorem ok_root_4_5_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.l suffix11205 = some suffix11206 := by decide +kernel

private theorem ok_root_4_5_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.l T5_1.l.r suffix11206 = some suffix11207 := by decide +kernel

private theorem ok_root_4_5_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.l suffix11207 = some suffix11208 := by decide +kernel

private theorem ok_root_4_5_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_5.r.r T5_1.l.r suffix11208 = some suffix11209 := by decide +kernel

private theorem ok_root_4_5_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.l suffix11209 = some suffix11242 := by decide +kernel

private theorem ok_root_4_5_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.l T5_1.l.r suffix11242 = some suffix11274 := by decide +kernel

private theorem ok_root_4_5_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.l suffix11274 = some suffix11307 := by decide +kernel

private theorem ok_root_4_5_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_5.r.r T5_1.l.r suffix11307 = some suffix11340 := by decide +kernel

private theorem ok_root_4_5_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.l suffix11340 = some suffix11341 := by decide +kernel

private theorem ok_root_4_5_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.l T5_1.l.r suffix11341 = some suffix11342 := by decide +kernel

private theorem ok_root_4_5_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.l suffix11342 = some suffix11343 := by decide +kernel

private theorem ok_root_4_5_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_5.r.r T5_1.l.r suffix11343 = some suffix11344 := by decide +kernel

private theorem ok_root_4_5_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.l suffix10829 = some suffix11344 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.l suffix10830 = some suffix11344
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11073)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10863)
            · exact ok_root_4_5_1_b30_b0
            · exact ok_root_4_5_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
            · exact ok_root_4_5_1_b30_b2
            · exact ok_root_4_5_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_4_5_1_b30_b4
            · exact ok_root_4_5_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
            · exact ok_root_4_5_1_b30_b6
            · exact ok_root_4_5_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10989)
            · exact ok_root_4_5_1_b30_b8
            · exact ok_root_4_5_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11039)
            · exact ok_root_4_5_1_b30_b10
            · exact ok_root_4_5_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11070)
            · exact ok_root_4_5_1_b30_b12
            · exact ok_root_4_5_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11072)
            · exact ok_root_4_5_1_b30_b14
            · exact ok_root_4_5_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11106)
            · exact ok_root_4_5_1_b30_b16
            · exact ok_root_4_5_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11172)
            · exact ok_root_4_5_1_b30_b18
            · exact ok_root_4_5_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
            · exact ok_root_4_5_1_b30_b20
            · exact ok_root_4_5_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11208)
            · exact ok_root_4_5_1_b30_b22
            · exact ok_root_4_5_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11242)
            · exact ok_root_4_5_1_b30_b24
            · exact ok_root_4_5_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11307)
            · exact ok_root_4_5_1_b30_b26
            · exact ok_root_4_5_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11341)
            · exact ok_root_4_5_1_b30_b28
            · exact ok_root_4_5_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11343)
            · exact ok_root_4_5_1_b30_b30
            · exact ok_root_4_5_1_b30_b31

private theorem ok_root_4_5_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_5.r T5_1.r suffix11344 = some suffix11476 := by decide +kernel

private theorem ok_root_4_5_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_1.v) T1_2 T2_11 T3_4 T4_5 T5_1 suffix6757 = some suffix11476 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_11 T3_4 T4_5 T5_1 suffix6758 = some suffix11476
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7836)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
            · exact ok_root_4_5_1_b0
            · exact ok_root_4_5_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7184)
            · exact ok_root_4_5_1_b2
            · exact ok_root_4_5_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_4_5_1_b4
            · exact ok_root_4_5_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
            · exact ok_root_4_5_1_b6
            · exact ok_root_4_5_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
            · exact ok_root_4_5_1_b8
            · exact ok_root_4_5_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
            · exact ok_root_4_5_1_b10
            · exact ok_root_4_5_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
            · exact ok_root_4_5_1_b12
            · exact ok_root_4_5_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7833)
            · exact ok_root_4_5_1_b14
            · exact ok_root_4_5_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
            · exact ok_root_4_5_1_b16
            · exact ok_root_4_5_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
            · exact ok_root_4_5_1_b18
            · exact ok_root_4_5_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8896)
            · exact ok_root_4_5_1_b20
            · exact ok_root_4_5_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_4_5_1_b22
            · exact ok_root_4_5_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
            · exact ok_root_4_5_1_b24
            · exact ok_root_4_5_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10474)
            · exact ok_root_4_5_1_b26
            · exact ok_root_4_5_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10826)
            · exact ok_root_4_5_1_b28
            · exact ok_root_4_5_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11344)
            · exact ok_root_4_5_1_b30
            · exact ok_root_4_5_1_b31

private theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix11476 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix11479 = some suffix11479 := by decide +kernel

private theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix11479 = some suffix11481 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix795 = some suffix11481 := by
  have h12 : allH [] run_root_4_5 suffix11481 = some suffix11481 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

private noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_6.v).add v.v) T1_2 T2_11 T3_4 T4_6 v

private theorem ok_root_4_6_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.l suffix11482 = some suffix11489 := by decide +kernel

private theorem ok_root_4_6_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_0.r suffix11489 = some suffix11650 := by decide +kernel

private theorem ok_root_4_6_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.l suffix11650 = some suffix11650 := by decide +kernel

private theorem ok_root_4_6_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_0.r suffix11650 = some suffix11651 := by decide +kernel

private theorem ok_root_4_6_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.l suffix11651 = some suffix11655 := by decide +kernel

private theorem ok_root_4_6_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_0.r suffix11655 = some suffix11742 := by decide +kernel

private theorem ok_root_4_6_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_0.l suffix11742 = some suffix11742 := by decide +kernel

private theorem ok_root_4_6_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_0.r suffix11742 = some suffix11743 := by decide +kernel

private theorem ok_root_4_6_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_6.l T5_0.l suffix11743 = some suffix11744 := by decide +kernel

private theorem ok_root_4_6_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_6.l T5_0.r suffix11744 = some suffix11799 := by decide +kernel

private theorem ok_root_4_6_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.l T4_6.r T5_0.l suffix11799 = some suffix11799 := by decide +kernel

private theorem ok_root_4_6_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.l T4_6.r T5_0.r suffix11799 = some suffix11800 := by decide +kernel

private theorem ok_root_4_6_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_6.l T5_0.l suffix11800 = some suffix11801 := by decide +kernel

private theorem ok_root_4_6_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_6.l T5_0.r suffix11801 = some suffix11847 := by decide +kernel

private theorem ok_root_4_6_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.l T2_11.r T3_4.r T4_6.r T5_0.l suffix11847 = some suffix11847 := by decide +kernel

private theorem ok_root_4_6_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.l T2_11.r T3_4.r T4_6.r T5_0.r suffix11847 = some suffix11848 := by decide +kernel

private theorem ok_root_4_6_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_6.l T5_0.l suffix11848 = some suffix11849 := by decide +kernel

private theorem ok_root_4_6_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.l T4_6.l T5_0.r suffix11849 = some suffix12014 := by decide +kernel

private theorem ok_root_4_6_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.l T4_6.r T5_0.l suffix12014 = some suffix12014 := by decide +kernel

private theorem ok_root_4_6_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.l T4_6.r T5_0.r suffix12014 = some suffix12015 := by decide +kernel

private theorem ok_root_4_6_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.r T4_6.l T5_0.l suffix12015 = some suffix12016 := by decide +kernel

private theorem ok_root_4_6_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.r T4_6.l T5_0.r suffix12016 = some suffix12150 := by decide +kernel

private theorem ok_root_4_6_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_11.l T3_4.r T4_6.r T5_0.l suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_4_6_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_11.l T3_4.r T4_6.r T5_0.r suffix12150 = some suffix12151 := by decide +kernel

private theorem ok_root_4_6_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.l T4_6.l T5_0.l suffix12151 = some suffix12151 := by decide +kernel

private theorem ok_root_4_6_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.l T4_6.l T5_0.r suffix12151 = some suffix12230 := by decide +kernel

private theorem ok_root_4_6_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.l T4_6.r T5_0.l suffix12230 = some suffix12230 := by decide +kernel

private theorem ok_root_4_6_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.l T4_6.r T5_0.r suffix12230 = some suffix12231 := by decide +kernel

private theorem ok_root_4_6_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.r T4_6.l T5_0.l suffix12231 = some suffix12232 := by decide +kernel

private theorem ok_root_4_6_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.r T4_6.l T5_0.r suffix12232 = some suffix12317 := by decide +kernel

private theorem ok_root_4_6_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_0.l.v) T1_2.r T2_11.r T3_4.r T4_6.r T5_0.l suffix12317 = some suffix12317 := by decide +kernel

private theorem ok_root_4_6_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_0.r.v) T1_2.r T2_11.r T3_4.r T4_6.r T5_0.r suffix12317 = some suffix12318 := by decide +kernel

private theorem ok_root_4_6_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_6.v).add T5_0.v) T1_2 T2_11 T3_4 T4_6 T5_0 suffix11481 = some suffix12318 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_11 T3_4 T4_6 T5_0 suffix11482 = some suffix12318
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11848)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11743)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11489)
            · exact ok_root_4_6_0_b0
            · exact ok_root_4_6_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11650)
            · exact ok_root_4_6_0_b2
            · exact ok_root_4_6_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11655)
            · exact ok_root_4_6_0_b4
            · exact ok_root_4_6_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11742)
            · exact ok_root_4_6_0_b6
            · exact ok_root_4_6_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11744)
            · exact ok_root_4_6_0_b8
            · exact ok_root_4_6_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
            · exact ok_root_4_6_0_b10
            · exact ok_root_4_6_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11801)
            · exact ok_root_4_6_0_b12
            · exact ok_root_4_6_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11847)
            · exact ok_root_4_6_0_b14
            · exact ok_root_4_6_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11849)
            · exact ok_root_4_6_0_b16
            · exact ok_root_4_6_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12014)
            · exact ok_root_4_6_0_b18
            · exact ok_root_4_6_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12016)
            · exact ok_root_4_6_0_b20
            · exact ok_root_4_6_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_4_6_0_b22
            · exact ok_root_4_6_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12151)
            · exact ok_root_4_6_0_b24
            · exact ok_root_4_6_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12230)
            · exact ok_root_4_6_0_b26
            · exact ok_root_4_6_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12232)
            · exact ok_root_4_6_0_b28
            · exact ok_root_4_6_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12317)
            · exact ok_root_4_6_0_b30
            · exact ok_root_4_6_0_b31

private theorem ok_root_4_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_1.l suffix12319 = some suffix12382 := by decide +kernel

private theorem ok_root_4_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_6.l T5_1.r suffix12382 = some suffix12383 := by decide +kernel

private theorem ok_root_4_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_1.l suffix12383 = some suffix12384 := by decide +kernel

private theorem ok_root_4_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.l T4_6.r T5_1.r suffix12384 = some suffix12384 := by decide +kernel

private theorem ok_root_4_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_1.l suffix12384 = some suffix12424 := by decide +kernel

private theorem ok_root_4_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_6.l T5_1.r suffix12424 = some suffix12424 := by decide +kernel

private theorem ok_root_4_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_1.l suffix12424 = some suffix12425 := by decide +kernel

private theorem ok_root_4_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_2.l T2_11.l T3_4.r T4_6.r T5_1.r suffix12425 = some suffix12425 := by decide +kernel

private theorem ok_root_4_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_6.l T5_1.l suffix12425 = some suffix12570 := by decide +kernel

private theorem ok_root_4_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_6.l T5_1.r suffix12570 = some suffix12576 := by decide +kernel

private theorem ok_root_4_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.l T4_6.r T5_1.l suffix12576 = some suffix12577 := by decide +kernel

private theorem ok_root_4_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.l T4_6.r T5_1.r suffix12577 = some suffix12578 := by decide +kernel

private theorem ok_root_4_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_6.l T5_1.l suffix12578 = some suffix12690 := by decide +kernel

private theorem ok_root_4_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_6.l T5_1.r suffix12690 = some suffix12694 := by decide +kernel

private theorem ok_root_4_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_2.l T2_11.r T3_4.r T4_6.r T5_1.l suffix12694 = some suffix12695 := by decide +kernel

private theorem ok_root_4_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_2.l T2_11.r T3_4.r T4_6.r T5_1.r suffix12695 = some suffix12696 := by decide +kernel

private theorem ok_root_4_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_6.l T5_1.l suffix12696 = some suffix12893 := by decide +kernel

private theorem ok_root_4_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_6.l T5_1.r suffix12893 = some suffix12896 := by decide +kernel

private theorem ok_root_4_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.l T4_6.r T5_1.l suffix12896 = some suffix12897 := by decide +kernel

private theorem ok_root_4_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.l T4_6.r T5_1.r suffix12897 = some suffix12897 := by decide +kernel

private theorem ok_root_4_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.r T4_6.l T5_1.l suffix12897 = some suffix13048 := by decide +kernel

private theorem ok_root_4_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.r T4_6.l T5_1.r suffix13048 = some suffix13052 := by decide +kernel

private theorem ok_root_4_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_2.r T2_11.l T3_4.r T4_6.r T5_1.l suffix13052 = some suffix13053 := by decide +kernel

private theorem ok_root_4_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.l.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_2.r T2_11.l T3_4.r T4_6.r T5_1.r suffix13053 = some suffix13053 := by decide +kernel

private theorem ok_root_4_6_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_6.l.l T5_1.l.l suffix13054 = some suffix13087 := by decide +kernel

private theorem ok_root_4_6_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_6.l.l T5_1.l.r suffix13087 = some suffix13113 := by decide +kernel

private theorem ok_root_4_6_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_6.l.r T5_1.l.l suffix13113 = some suffix13114 := by decide +kernel

private theorem ok_root_4_6_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.l T4_6.l.r T5_1.l.r suffix13114 = some suffix13115 := by decide +kernel

private theorem ok_root_4_6_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_6.l.l T5_1.l.l suffix13115 = some suffix13148 := by decide +kernel

private theorem ok_root_4_6_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_6.l.l T5_1.l.r suffix13148 = some suffix13181 := by decide +kernel

private theorem ok_root_4_6_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_6.l.r T5_1.l.l suffix13181 = some suffix13182 := by decide +kernel

private theorem ok_root_4_6_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.l.r T4_6.l.r T5_1.l.r suffix13182 = some suffix13198 := by decide +kernel

private theorem ok_root_4_6_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_6.l.l T5_1.l.l suffix13198 = some suffix13199 := by decide +kernel

private theorem ok_root_4_6_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_6.l.l T5_1.l.r suffix13199 = some suffix13220 := by decide +kernel

private theorem ok_root_4_6_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_6.l.r T5_1.l.l suffix13220 = some suffix13221 := by decide +kernel

private theorem ok_root_4_6_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.l T4_6.l.r T5_1.l.r suffix13221 = some suffix13222 := by decide +kernel

private theorem ok_root_4_6_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_6.l.l T5_1.l.l suffix13222 = some suffix13255 := by decide +kernel

private theorem ok_root_4_6_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_6.l.l T5_1.l.r suffix13255 = some suffix13288 := by decide +kernel

private theorem ok_root_4_6_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_6.l.r T5_1.l.l suffix13288 = some suffix13289 := by decide +kernel

private theorem ok_root_4_6_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.l.r T4_6.l.r T5_1.l.r suffix13289 = some suffix13290 := by decide +kernel

private theorem ok_root_4_6_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_6.l.l T5_1.l.l suffix13290 = some suffix13316 := by decide +kernel

private theorem ok_root_4_6_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_6.l.l T5_1.l.r suffix13316 = some suffix13340 := by decide +kernel

private theorem ok_root_4_6_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_6.l.r T5_1.l.l suffix13340 = some suffix13341 := by decide +kernel

private theorem ok_root_4_6_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.l T4_6.l.r T5_1.l.r suffix13341 = some suffix13342 := by decide +kernel

private theorem ok_root_4_6_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_6.l.l T5_1.l.l suffix13342 = some suffix13375 := by decide +kernel

private theorem ok_root_4_6_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_6.l.l T5_1.l.r suffix13375 = some suffix13408 := by decide +kernel

private theorem ok_root_4_6_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_6.l.r T5_1.l.l suffix13408 = some suffix13409 := by decide +kernel

private theorem ok_root_4_6_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.l.r T4_6.l.r T5_1.l.r suffix13409 = some suffix13424 := by decide +kernel

private theorem ok_root_4_6_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_6.l.l T5_1.l.l suffix13424 = some suffix13425 := by decide +kernel

private theorem ok_root_4_6_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_6.l.l T5_1.l.r suffix13425 = some suffix13446 := by decide +kernel

private theorem ok_root_4_6_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_6.l.r T5_1.l.l suffix13446 = some suffix13447 := by decide +kernel

private theorem ok_root_4_6_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.l T4_6.l.r T5_1.l.r suffix13447 = some suffix13448 := by decide +kernel

private theorem ok_root_4_6_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_6.l.l T5_1.l.l suffix13448 = some suffix13479 := by decide +kernel

private theorem ok_root_4_6_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_6.l.l T5_1.l.r suffix13479 = some suffix13512 := by decide +kernel

private theorem ok_root_4_6_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_6.l.r T5_1.l.l suffix13512 = some suffix13513 := by decide +kernel

private theorem ok_root_4_6_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.l.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.l.r T4_6.l.r T5_1.l.r suffix13513 = some suffix13514 := by decide +kernel

private theorem ok_root_4_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.l T4_6.l T5_1.l suffix13053 = some suffix13514 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.l T4_6.l T5_1.l suffix13054 = some suffix13514
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13290)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13198)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13087)
            · exact ok_root_4_6_1_b24_b0
            · exact ok_root_4_6_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13114)
            · exact ok_root_4_6_1_b24_b2
            · exact ok_root_4_6_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13148)
            · exact ok_root_4_6_1_b24_b4
            · exact ok_root_4_6_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13182)
            · exact ok_root_4_6_1_b24_b6
            · exact ok_root_4_6_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13199)
            · exact ok_root_4_6_1_b24_b8
            · exact ok_root_4_6_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13221)
            · exact ok_root_4_6_1_b24_b10
            · exact ok_root_4_6_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13255)
            · exact ok_root_4_6_1_b24_b12
            · exact ok_root_4_6_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13289)
            · exact ok_root_4_6_1_b24_b14
            · exact ok_root_4_6_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13424)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13316)
            · exact ok_root_4_6_1_b24_b16
            · exact ok_root_4_6_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13341)
            · exact ok_root_4_6_1_b24_b18
            · exact ok_root_4_6_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13375)
            · exact ok_root_4_6_1_b24_b20
            · exact ok_root_4_6_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13409)
            · exact ok_root_4_6_1_b24_b22
            · exact ok_root_4_6_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13425)
            · exact ok_root_4_6_1_b24_b24
            · exact ok_root_4_6_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13447)
            · exact ok_root_4_6_1_b24_b26
            · exact ok_root_4_6_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13479)
            · exact ok_root_4_6_1_b24_b28
            · exact ok_root_4_6_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13513)
            · exact ok_root_4_6_1_b24_b30
            · exact ok_root_4_6_1_b24_b31

private theorem ok_root_4_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_6.l T5_1.r suffix13514 = some suffix13619 := by decide +kernel

private theorem ok_root_4_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.l T4_6.r T5_1.l suffix13619 = some suffix13620 := by decide +kernel

private theorem ok_root_4_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.l.v).add T4_6.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.l T4_6.r T5_1.r suffix13620 = some suffix13621 := by decide +kernel

private theorem ok_root_4_6_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_6.l.l T5_1.l.l suffix13622 = some suffix13655 := by decide +kernel

private theorem ok_root_4_6_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_6.l.l T5_1.l.r suffix13655 = some suffix13688 := by decide +kernel

private theorem ok_root_4_6_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_6.l.r T5_1.l.l suffix13688 = some suffix13721 := by decide +kernel

private theorem ok_root_4_6_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.l T4_6.l.r T5_1.l.r suffix13721 = some suffix13743 := by decide +kernel

private theorem ok_root_4_6_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_6.l.l T5_1.l.l suffix13743 = some suffix13744 := by decide +kernel

private theorem ok_root_4_6_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_6.l.l T5_1.l.r suffix13744 = some suffix13745 := by decide +kernel

private theorem ok_root_4_6_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_6.l.r T5_1.l.l suffix13745 = some suffix13746 := by decide +kernel

private theorem ok_root_4_6_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.l T3_4.r.r T4_6.l.r T5_1.l.r suffix13746 = some suffix13747 := by decide +kernel

private theorem ok_root_4_6_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_6.l.l T5_1.l.l suffix13747 = some suffix13779 := by decide +kernel

private theorem ok_root_4_6_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_6.l.l T5_1.l.r suffix13779 = some suffix13812 := by decide +kernel

private theorem ok_root_4_6_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_6.l.r T5_1.l.l suffix13812 = some suffix13835 := by decide +kernel

private theorem ok_root_4_6_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.l T4_6.l.r T5_1.l.r suffix13835 = some suffix13864 := by decide +kernel

private theorem ok_root_4_6_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_6.l.l T5_1.l.l suffix13864 = some suffix13865 := by decide +kernel

private theorem ok_root_4_6_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_6.l.l T5_1.l.r suffix13865 = some suffix13866 := by decide +kernel

private theorem ok_root_4_6_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_6.l.r T5_1.l.l suffix13866 = some suffix13867 := by decide +kernel

private theorem ok_root_4_6_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.l T2_11.r.r T3_4.r.r T4_6.l.r T5_1.l.r suffix13867 = some suffix13868 := by decide +kernel

private theorem ok_root_4_6_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_6.l.l T5_1.l.l suffix13868 = some suffix13901 := by decide +kernel

private theorem ok_root_4_6_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_6.l.l T5_1.l.r suffix13901 = some suffix13934 := by decide +kernel

private theorem ok_root_4_6_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_6.l.r T5_1.l.l suffix13934 = some suffix13935 := by decide +kernel

private theorem ok_root_4_6_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.l T4_6.l.r T5_1.l.r suffix13935 = some suffix13962 := by decide +kernel

private theorem ok_root_4_6_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_6.l.l T5_1.l.l suffix13962 = some suffix13963 := by decide +kernel

private theorem ok_root_4_6_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_6.l.l T5_1.l.r suffix13963 = some suffix13964 := by decide +kernel

private theorem ok_root_4_6_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_6.l.r T5_1.l.l suffix13964 = some suffix13965 := by decide +kernel

private theorem ok_root_4_6_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.l.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.l T3_4.r.r T4_6.l.r T5_1.l.r suffix13965 = some suffix13966 := by decide +kernel

private theorem ok_root_4_6_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_6.l.l T5_1.l.l suffix13966 = some suffix13999 := by decide +kernel

private theorem ok_root_4_6_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_6.l.l T5_1.l.r suffix13999 = some suffix14032 := by decide +kernel

private theorem ok_root_4_6_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_6.l.r T5_1.l.l suffix14032 = some suffix14033 := by decide +kernel

private theorem ok_root_4_6_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.l.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.l T4_6.l.r T5_1.l.r suffix14033 = some suffix14034 := by decide +kernel

private theorem ok_root_4_6_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_6.l.l T5_1.l.l suffix14034 = some suffix14035 := by decide +kernel

private theorem ok_root_4_6_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.l.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_6.l.l T5_1.l.r suffix14035 = some suffix14036 := by decide +kernel

private theorem ok_root_4_6_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.l.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_6.l.r T5_1.l.l suffix14036 = some suffix14037 := by decide +kernel

private theorem ok_root_4_6_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_11.r.r.v).add T3_4.r.r.v).add T4_6.l.r.v).add T5_1.l.r.v) T1_2.r.r T2_11.r.r T3_4.r.r T4_6.l.r T5_1.l.r suffix14037 = some suffix14038 := by decide +kernel

private theorem ok_root_4_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_6.l T5_1.l suffix13621 = some suffix14038 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_11.r T3_4.r T4_6.l T5_1.l suffix13622 = some suffix14038
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13868)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13747)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13655)
            · exact ok_root_4_6_1_b28_b0
            · exact ok_root_4_6_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13721)
            · exact ok_root_4_6_1_b28_b2
            · exact ok_root_4_6_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13744)
            · exact ok_root_4_6_1_b28_b4
            · exact ok_root_4_6_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13746)
            · exact ok_root_4_6_1_b28_b6
            · exact ok_root_4_6_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13864)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13779)
            · exact ok_root_4_6_1_b28_b8
            · exact ok_root_4_6_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
            · exact ok_root_4_6_1_b28_b10
            · exact ok_root_4_6_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13865)
            · exact ok_root_4_6_1_b28_b12
            · exact ok_root_4_6_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13867)
            · exact ok_root_4_6_1_b28_b14
            · exact ok_root_4_6_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13966)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13901)
            · exact ok_root_4_6_1_b28_b16
            · exact ok_root_4_6_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13935)
            · exact ok_root_4_6_1_b28_b18
            · exact ok_root_4_6_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13964)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13963)
            · exact ok_root_4_6_1_b28_b20
            · exact ok_root_4_6_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13965)
            · exact ok_root_4_6_1_b28_b22
            · exact ok_root_4_6_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13999)
            · exact ok_root_4_6_1_b28_b24
            · exact ok_root_4_6_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14033)
            · exact ok_root_4_6_1_b28_b26
            · exact ok_root_4_6_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14035)
            · exact ok_root_4_6_1_b28_b28
            · exact ok_root_4_6_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14037)
            · exact ok_root_4_6_1_b28_b30
            · exact ok_root_4_6_1_b28_b31

private theorem ok_root_4_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.l.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_6.l T5_1.r suffix14038 = some suffix14171 := by decide +kernel

private theorem ok_root_4_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.l.v) T1_2.r T2_11.r T3_4.r T4_6.r T5_1.l suffix14171 = some suffix14172 := by decide +kernel

private theorem ok_root_4_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_11.r.v).add T3_4.r.v).add T4_6.r.v).add T5_1.r.v) T1_2.r T2_11.r T3_4.r T4_6.r T5_1.r suffix14172 = some suffix14176 := by decide +kernel

private theorem ok_root_4_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_11.v).add T3_4.v).add T4_6.v).add T5_1.v) T1_2 T2_11 T3_4 T4_6 T5_1 suffix12318 = some suffix14176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_11 T3_4 T4_6 T5_1 suffix12319 = some suffix14176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12425)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12382)
            · exact ok_root_4_6_1_b0
            · exact ok_root_4_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12384)
            · exact ok_root_4_6_1_b2
            · exact ok_root_4_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12424)
            · exact ok_root_4_6_1_b4
            · exact ok_root_4_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12425)
            · exact ok_root_4_6_1_b6
            · exact ok_root_4_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12570)
            · exact ok_root_4_6_1_b8
            · exact ok_root_4_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12577)
            · exact ok_root_4_6_1_b10
            · exact ok_root_4_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12690)
            · exact ok_root_4_6_1_b12
            · exact ok_root_4_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12695)
            · exact ok_root_4_6_1_b14
            · exact ok_root_4_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13053)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12893)
            · exact ok_root_4_6_1_b16
            · exact ok_root_4_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12897)
            · exact ok_root_4_6_1_b18
            · exact ok_root_4_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13048)
            · exact ok_root_4_6_1_b20
            · exact ok_root_4_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13053)
            · exact ok_root_4_6_1_b22
            · exact ok_root_4_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13514)
            · exact ok_root_4_6_1_b24
            · exact ok_root_4_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13620)
            · exact ok_root_4_6_1_b26
            · exact ok_root_4_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14038)
            · exact ok_root_4_6_1_b28
            · exact ok_root_4_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14172)
            · exact ok_root_4_6_1_b30
            · exact ok_root_4_6_1_b31

private theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix14176 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_8 : run_root_4_6 T5_8 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix14179 = some suffix14179 := by decide +kernel

private theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix14179 = some suffix14180 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix11481 = some suffix14180 := by
  have h12 : allH [] run_root_4_6 suffix14180 = some suffix14180 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

private theorem ok_root_4_7 : run_root_4 T4_7 suffix14180 = some suffix14182 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix14182 = some suffix14182 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix14182 = some suffix14182 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix14182 = some suffix14182 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14182 = some suffix14182 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix723 = some suffix14182 := by
  have h12 : allH [] run_root_4 suffix14182 = some suffix14182 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14182 = some suffix14231 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14231 = some suffix14241 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14241 = some suffix14254 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14254 = some suffix14285 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14285 = some suffix14304 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14304 = some suffix14311 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14311 = some suffix14320 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_11.v) T1_2 T2_11 L3 L4 L5 suffix0 = some suffix14320 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_2_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_2 T2_11 L3 L4 L5 hs_2_11 = true := by
  rw [Replay02_11.original]
  exact Replay02_11.checked
#print axioms sub2_2_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_2_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
