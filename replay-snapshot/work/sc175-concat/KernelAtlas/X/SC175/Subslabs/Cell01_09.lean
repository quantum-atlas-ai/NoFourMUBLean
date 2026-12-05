import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_09
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_9.v).add v.v) T1_1 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add v.v) T1_1 T2_9 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix18 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix18 = some suffix20 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix20 = some suffix22 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix22 = some suffix22 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix22 = some suffix22 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix22 = some suffix22 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix22 = some suffix22 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix22 = some suffix30 := by decide +kernel

private noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add T4_8.v).add v.v) T1_1 T2_9 T3_1 T4_8 v

private theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix30 = some suffix30 := by decide +kernel

private theorem ok_root_1_8_6 : run_root_1_8 T5_6 suffix30 = some suffix96 := by decide +kernel

private theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.l suffix97 = some suffix99 := by decide +kernel

private theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.r suffix99 = some suffix100 := by decide +kernel

private theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.l suffix100 = some suffix101 := by decide +kernel

private theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.r suffix101 = some suffix102 := by decide +kernel

private theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.l suffix102 = some suffix103 := by decide +kernel

private theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.r suffix103 = some suffix104 := by decide +kernel

private theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.l suffix104 = some suffix105 := by decide +kernel

private theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.r suffix105 = some suffix106 := by decide +kernel

private theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.l suffix106 = some suffix204 := by decide +kernel

private theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.r suffix204 = some suffix246 := by decide +kernel

private theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.l suffix246 = some suffix387 := by decide +kernel

private theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.r suffix387 = some suffix484 := by decide +kernel

private theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.l suffix484 = some suffix573 := by decide +kernel

private theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.r suffix573 = some suffix654 := by decide +kernel

private theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.l suffix654 = some suffix859 := by decide +kernel

private theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.r suffix859 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.l suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.r suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.l suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.r suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.l suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.r suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.l suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.r suffix1038 = some suffix1038 := by decide +kernel

private theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1038 = some suffix1039 := by decide +kernel

private theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.r suffix1039 = some suffix1040 := by decide +kernel

private theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.l suffix1040 = some suffix1043 := by decide +kernel

private theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.r suffix1043 = some suffix1047 := by decide +kernel

private theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.l suffix1047 = some suffix1047 := by decide +kernel

private theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.r suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.l suffix1048 = some suffix1051 := by decide +kernel

private theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.r suffix1051 = some suffix1058 := by decide +kernel

private theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_1 T2_9 T3_1 T4_8 T5_7 suffix96 = some suffix1058 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_9 T3_1 T4_8 T5_7 suffix97 = some suffix1058
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix99)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix101)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix103)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix105)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix204)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

private theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix1058 = some suffix1067 := by decide +kernel

private theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix1067 = some suffix1068 := by decide +kernel

private theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix1068 = some suffix1068 := by decide +kernel

private theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix1068 = some suffix1068 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix30 = some suffix1068 := by
  have h12 : allH [] run_root_1_8 suffix1068 = some suffix1068 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

private theorem ok_root_1_9 : run_root_1 T4_9 suffix1068 = some suffix1096 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix1096 = some suffix1096 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix1096 = some suffix1096 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix18 = some suffix1096 := by
  have h12 : allH [] run_root_1 suffix1096 = some suffix1096 := rfl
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

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_2.v).add v.v) T1_1 T2_9 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix1096 = some suffix1096 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix1096 = some suffix1105 := by decide +kernel

private noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_2.v).add T4_2.v).add v.v) T1_1 T2_9 T3_2 T4_2 v

private theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix1105 = some suffix1105 := by decide +kernel

private theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix1105 = some suffix1105 := by decide +kernel

private theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix1105 = some suffix1105 := by decide +kernel

private theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix1105 = some suffix1105 := by decide +kernel

private theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix1105 = some suffix1136 := by decide +kernel

private theorem ok_root_2_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.l suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_2_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.r suffix1138 = some suffix1138 := by decide +kernel

private theorem ok_root_2_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.l suffix1138 = some suffix1138 := by decide +kernel

private theorem ok_root_2_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.r suffix1138 = some suffix1138 := by decide +kernel

private theorem ok_root_2_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.l suffix1138 = some suffix1170 := by decide +kernel

private theorem ok_root_2_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.r suffix1170 = some suffix1171 := by decide +kernel

private theorem ok_root_2_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.l suffix1171 = some suffix1184 := by decide +kernel

private theorem ok_root_2_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.r suffix1184 = some suffix1185 := by decide +kernel

private theorem ok_root_2_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.l suffix1185 = some suffix1187 := by decide +kernel

private theorem ok_root_2_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.r suffix1187 = some suffix1187 := by decide +kernel

private theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.l suffix1187 = some suffix1188 := by decide +kernel

private theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.r suffix1188 = some suffix1188 := by decide +kernel

private theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.l suffix1188 = some suffix1344 := by decide +kernel

private theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.r suffix1344 = some suffix1383 := by decide +kernel

private theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.l suffix1383 = some suffix1529 := by decide +kernel

private theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.r suffix1529 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.r T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.l T4_2.r T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.r T4_2.l T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.r T4_2.l T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.r T4_2.r T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.r T4_2.r T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.r T3_2.l T4_2.l T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.r T3_2.l T4_2.l T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.r T3_2.l T4_2.r T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.r T3_2.l T4_2.r T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.r T3_2.r T4_2.l T5_5.l suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.r T3_2.r T4_2.l T5_5.r suffix1567 = some suffix1567 := by decide +kernel

private theorem ok_root_2_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.r T3_2.r T4_2.r T5_5.l suffix1567 = some suffix1568 := by decide +kernel

private theorem ok_root_2_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.r T3_2.r T4_2.r T5_5.r suffix1568 = some suffix1568 := by decide +kernel

private theorem ok_root_2_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_2.v).add T4_2.v).add T5_5.v) T1_1 T2_9 T3_2 T4_2 T5_5 suffix1136 = some suffix1568 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_9 T3_2 T4_2 T5_5 suffix1137 = some suffix1568
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_2_2_5_b0
            · exact ok_root_2_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_2_2_5_b2
            · exact ok_root_2_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_2_2_5_b4
            · exact ok_root_2_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1184)
            · exact ok_root_2_2_5_b6
            · exact ok_root_2_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1187)
            · exact ok_root_2_2_5_b8
            · exact ok_root_2_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_2_2_5_b10
            · exact ok_root_2_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
            · exact ok_root_2_2_5_b12
            · exact ok_root_2_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1529)
            · exact ok_root_2_2_5_b14
            · exact ok_root_2_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b16
            · exact ok_root_2_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b18
            · exact ok_root_2_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b20
            · exact ok_root_2_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b22
            · exact ok_root_2_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b24
            · exact ok_root_2_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b26
            · exact ok_root_2_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
            · exact ok_root_2_2_5_b28
            · exact ok_root_2_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
            · exact ok_root_2_2_5_b30
            · exact ok_root_2_2_5_b31

private theorem ok_root_2_2_6 : run_root_2_2 T5_6 suffix1568 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2_7 : run_root_2_2 T5_7 suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2_8 : run_root_2_2 T5_8 suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2_9 : run_root_2_2 T5_9 suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2_10 : run_root_2_2 T5_10 suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2_11 : run_root_2_2 T5_11 suffix1569 = some suffix1569 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix1105 = some suffix1569 := by
  have h12 : allH [] run_root_2_2 suffix1569 = some suffix1569 := rfl
  have h11 := prepend (f := run_root_2_2) ok_root_2_2_11 h12
  have h10 := prepend (f := run_root_2_2) ok_root_2_2_10 h11
  have h9 := prepend (f := run_root_2_2) ok_root_2_2_9 h10
  have h8 := prepend (f := run_root_2_2) ok_root_2_2_8 h9
  have h7 := prepend (f := run_root_2_2) ok_root_2_2_7 h8
  have h6 := prepend (f := run_root_2_2) ok_root_2_2_6 h7
  have h5 := prepend (f := run_root_2_2) ok_root_2_2_5 h6
  have h4 := prepend (f := run_root_2_2) ok_root_2_2_4 h5
  have h3 := prepend (f := run_root_2_2) ok_root_2_2_3 h4
  have h2 := prepend (f := run_root_2_2) ok_root_2_2_2 h3
  have h1 := prepend (f := run_root_2_2) ok_root_2_2_1 h2
  have h0 := prepend (f := run_root_2_2) ok_root_2_2_0 h1
  exact h0

private theorem ok_root_2_3 : run_root_2 T4_3 suffix1569 = some suffix1576 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix1576 = some suffix1578 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix1578 = some suffix1579 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix1579 = some suffix1579 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix1579 = some suffix1580 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix1580 = some suffix1597 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix1597 = some suffix1602 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix1602 = some suffix1602 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix1602 = some suffix1602 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix1096 = some suffix1602 := by
  have h12 : allH [] run_root_2 suffix1602 = some suffix1602 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_3.v).add v.v) T1_1 T2_9 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix1602 = some suffix1602 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix1602 = some suffix1610 := by decide +kernel

private noncomputable def run_root_3_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_3.v).add T4_2.v).add v.v) T1_1 T2_9 T3_3 T4_2 v

private theorem ok_root_3_2_0 : run_root_3_2 T5_0 suffix1610 = some suffix1610 := by decide +kernel

private theorem ok_root_3_2_1 : run_root_3_2 T5_1 suffix1610 = some suffix1610 := by decide +kernel

private theorem ok_root_3_2_2 : run_root_3_2 T5_2 suffix1610 = some suffix1610 := by decide +kernel

private theorem ok_root_3_2_3 : run_root_3_2 T5_3 suffix1610 = some suffix1610 := by decide +kernel

private theorem ok_root_3_2_4 : run_root_3_2 T5_4 suffix1610 = some suffix1641 := by decide +kernel

private theorem ok_root_3_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_3.l T4_2.l T5_5.l suffix1642 = some suffix1659 := by decide +kernel

private theorem ok_root_3_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_3.l T4_2.l T5_5.r suffix1659 = some suffix1662 := by decide +kernel

private theorem ok_root_3_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_3.l T4_2.r T5_5.l suffix1662 = some suffix1685 := by decide +kernel

private theorem ok_root_3_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_3.l T4_2.r T5_5.r suffix1685 = some suffix1692 := by decide +kernel

private theorem ok_root_3_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_3.r T4_2.l T5_5.l suffix1692 = some suffix1693 := by decide +kernel

private theorem ok_root_3_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_3.r T4_2.l T5_5.r suffix1693 = some suffix1694 := by decide +kernel

private theorem ok_root_3_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_3.r T4_2.r T5_5.l suffix1694 = some suffix1701 := by decide +kernel

private theorem ok_root_3_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_3.r T4_2.r T5_5.r suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_3_2_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_3_2_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix1704 = some suffix1705 := by decide +kernel

private theorem ok_root_3_2_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix1705 = some suffix1738 := by decide +kernel

private theorem ok_root_3_2_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix1738 = some suffix1771 := by decide +kernel

private theorem ok_root_3_2_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix1771 = some suffix1772 := by decide +kernel

private theorem ok_root_3_2_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix1772 = some suffix1773 := by decide +kernel

private theorem ok_root_3_2_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix1773 = some suffix1804 := by decide +kernel

private theorem ok_root_3_2_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix1804 = some suffix1837 := by decide +kernel

private theorem ok_root_3_2_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix1837 = some suffix1838 := by decide +kernel

private theorem ok_root_3_2_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix1838 = some suffix1839 := by decide +kernel

private theorem ok_root_3_2_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix1839 = some suffix1872 := by decide +kernel

private theorem ok_root_3_2_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix1872 = some suffix1905 := by decide +kernel

private theorem ok_root_3_2_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix1905 = some suffix1906 := by decide +kernel

private theorem ok_root_3_2_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix1906 = some suffix1907 := by decide +kernel

private theorem ok_root_3_2_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix1907 = some suffix1938 := by decide +kernel

private theorem ok_root_3_2_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix1938 = some suffix1971 := by decide +kernel

private theorem ok_root_3_2_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.l suffix1971 = some suffix1971 := by decide +kernel

private theorem ok_root_3_2_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.l.l T5_5.l.r suffix1971 = some suffix1972 := by decide +kernel

private theorem ok_root_3_2_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.l suffix1972 = some suffix1973 := by decide +kernel

private theorem ok_root_3_2_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.l.r T5_5.l.r suffix1973 = some suffix1974 := by decide +kernel

private theorem ok_root_3_2_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.l suffix1974 = some suffix1974 := by decide +kernel

private theorem ok_root_3_2_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.l.l T5_5.l.r suffix1974 = some suffix1974 := by decide +kernel

private theorem ok_root_3_2_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.l suffix1974 = some suffix1975 := by decide +kernel

private theorem ok_root_3_2_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.l.r T5_5.l.r suffix1975 = some suffix1976 := by decide +kernel

private theorem ok_root_3_2_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.l suffix1976 = some suffix1976 := by decide +kernel

private theorem ok_root_3_2_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.l.l T5_5.l.r suffix1976 = some suffix1977 := by decide +kernel

private theorem ok_root_3_2_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.l suffix1977 = some suffix1978 := by decide +kernel

private theorem ok_root_3_2_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.l.r T5_5.l.r suffix1978 = some suffix1979 := by decide +kernel

private theorem ok_root_3_2_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.l suffix1979 = some suffix1979 := by decide +kernel

private theorem ok_root_3_2_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.l.l T5_5.l.r suffix1979 = some suffix1980 := by decide +kernel

private theorem ok_root_3_2_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.l suffix1980 = some suffix1981 := by decide +kernel

private theorem ok_root_3_2_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.l.r T5_5.l.r suffix1981 = some suffix1982 := by decide +kernel

private theorem ok_root_3_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_3.l T4_2.l T5_5.l suffix1702 = some suffix1982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_9.r T3_3.l T4_2.l T5_5.l suffix1703 = some suffix1982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_3_2_5_b8_b0
            · exact ok_root_3_2_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1738)
            · exact ok_root_3_2_5_b8_b2
            · exact ok_root_3_2_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_3_2_5_b8_b4
            · exact ok_root_3_2_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_3_2_5_b8_b6
            · exact ok_root_3_2_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1838)
            · exact ok_root_3_2_5_b8_b8
            · exact ok_root_3_2_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1872)
            · exact ok_root_3_2_5_b8_b10
            · exact ok_root_3_2_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
            · exact ok_root_3_2_5_b8_b12
            · exact ok_root_3_2_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
            · exact ok_root_3_2_5_b8_b14
            · exact ok_root_3_2_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_3_2_5_b8_b16
            · exact ok_root_3_2_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1973)
            · exact ok_root_3_2_5_b8_b18
            · exact ok_root_3_2_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1974)
            · exact ok_root_3_2_5_b8_b20
            · exact ok_root_3_2_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_3_2_5_b8_b22
            · exact ok_root_3_2_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
            · exact ok_root_3_2_5_b8_b24
            · exact ok_root_3_2_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1978)
            · exact ok_root_3_2_5_b8_b26
            · exact ok_root_3_2_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
            · exact ok_root_3_2_5_b8_b28
            · exact ok_root_3_2_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1981)
            · exact ok_root_3_2_5_b8_b30
            · exact ok_root_3_2_5_b8_b31

private theorem ok_root_3_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_3.l T4_2.l T5_5.r suffix1982 = some suffix2153 := by decide +kernel

private theorem ok_root_3_2_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.l suffix2154 = some suffix2187 := by decide +kernel

private theorem ok_root_3_2_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.r suffix2187 = some suffix2220 := by decide +kernel

private theorem ok_root_3_2_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.l suffix2220 = some suffix2221 := by decide +kernel

private theorem ok_root_3_2_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.r suffix2221 = some suffix2252 := by decide +kernel

private theorem ok_root_3_2_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.l suffix2252 = some suffix2285 := by decide +kernel

private theorem ok_root_3_2_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.r suffix2285 = some suffix2318 := by decide +kernel

private theorem ok_root_3_2_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.l suffix2318 = some suffix2319 := by decide +kernel

private theorem ok_root_3_2_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.r suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_3_2_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.l suffix2320 = some suffix2349 := by decide +kernel

private theorem ok_root_3_2_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.r suffix2349 = some suffix2382 := by decide +kernel

private theorem ok_root_3_2_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.l suffix2382 = some suffix2383 := by decide +kernel

private theorem ok_root_3_2_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.r suffix2383 = some suffix2412 := by decide +kernel

private theorem ok_root_3_2_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.l suffix2412 = some suffix2445 := by decide +kernel

private theorem ok_root_3_2_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.r suffix2445 = some suffix2478 := by decide +kernel

private theorem ok_root_3_2_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.l suffix2478 = some suffix2479 := by decide +kernel

private theorem ok_root_3_2_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.r suffix2479 = some suffix2512 := by decide +kernel

private theorem ok_root_3_2_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.l suffix2512 = some suffix2513 := by decide +kernel

private theorem ok_root_3_2_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.l.r suffix2513 = some suffix2514 := by decide +kernel

private theorem ok_root_3_2_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.l suffix2514 = some suffix2515 := by decide +kernel

private theorem ok_root_3_2_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.l.r suffix2515 = some suffix2516 := by decide +kernel

private theorem ok_root_3_2_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.l suffix2516 = some suffix2517 := by decide +kernel

private theorem ok_root_3_2_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.l.r suffix2517 = some suffix2518 := by decide +kernel

private theorem ok_root_3_2_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.l suffix2518 = some suffix2519 := by decide +kernel

private theorem ok_root_3_2_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.l.r suffix2519 = some suffix2520 := by decide +kernel

private theorem ok_root_3_2_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.l suffix2520 = some suffix2521 := by decide +kernel

private theorem ok_root_3_2_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.l.r suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_3_2_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.l suffix2522 = some suffix2523 := by decide +kernel

private theorem ok_root_3_2_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.l.r suffix2523 = some suffix2535 := by decide +kernel

private theorem ok_root_3_2_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.l suffix2535 = some suffix2536 := by decide +kernel

private theorem ok_root_3_2_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.l.r suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_3_2_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.l suffix2537 = some suffix2538 := by decide +kernel

private theorem ok_root_3_2_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.l.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.l.r suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_3_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_3.l T4_2.r T5_5.l suffix2153 = some suffix2539 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_9.r T3_3.l T4_2.r T5_5.l suffix2154 = some suffix2539
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_3_2_5_b10_b0
            · exact ok_root_3_2_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2221)
            · exact ok_root_3_2_5_b10_b2
            · exact ok_root_3_2_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_3_2_5_b10_b4
            · exact ok_root_3_2_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_3_2_5_b10_b6
            · exact ok_root_3_2_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
            · exact ok_root_3_2_5_b10_b8
            · exact ok_root_3_2_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_3_2_5_b10_b10
            · exact ok_root_3_2_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2445)
            · exact ok_root_3_2_5_b10_b12
            · exact ok_root_3_2_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2479)
            · exact ok_root_3_2_5_b10_b14
            · exact ok_root_3_2_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_3_2_5_b10_b16
            · exact ok_root_3_2_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_3_2_5_b10_b18
            · exact ok_root_3_2_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
            · exact ok_root_3_2_5_b10_b20
            · exact ok_root_3_2_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2519)
            · exact ok_root_3_2_5_b10_b22
            · exact ok_root_3_2_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
            · exact ok_root_3_2_5_b10_b24
            · exact ok_root_3_2_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2523)
            · exact ok_root_3_2_5_b10_b26
            · exact ok_root_3_2_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
            · exact ok_root_3_2_5_b10_b28
            · exact ok_root_3_2_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_3_2_5_b10_b30
            · exact ok_root_3_2_5_b10_b31

private theorem ok_root_3_2_5_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.l suffix2540 = some suffix2567 := by decide +kernel

private theorem ok_root_3_2_5_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.r suffix2567 = some suffix2568 := by decide +kernel

private theorem ok_root_3_2_5_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.l suffix2568 = some suffix2584 := by decide +kernel

private theorem ok_root_3_2_5_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.r suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_3_2_5_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.l suffix2585 = some suffix2618 := by decide +kernel

private theorem ok_root_3_2_5_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.r suffix2618 = some suffix2619 := by decide +kernel

private theorem ok_root_3_2_5_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.l suffix2619 = some suffix2620 := by decide +kernel

private theorem ok_root_3_2_5_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.r suffix2620 = some suffix2621 := by decide +kernel

private theorem ok_root_3_2_5_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.l suffix2621 = some suffix2654 := by decide +kernel

private theorem ok_root_3_2_5_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.r suffix2654 = some suffix2676 := by decide +kernel

private theorem ok_root_3_2_5_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.l suffix2676 = some suffix2705 := by decide +kernel

private theorem ok_root_3_2_5_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.r suffix2705 = some suffix2711 := by decide +kernel

private theorem ok_root_3_2_5_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.l suffix2711 = some suffix2744 := by decide +kernel

private theorem ok_root_3_2_5_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.r suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_3_2_5_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.l suffix2777 = some suffix2810 := by decide +kernel

private theorem ok_root_3_2_5_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.l T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.r suffix2810 = some suffix2832 := by decide +kernel

private theorem ok_root_3_2_5_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.l suffix2832 = some suffix2833 := by decide +kernel

private theorem ok_root_3_2_5_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.l T5_5.r.r suffix2833 = some suffix2833 := by decide +kernel

private theorem ok_root_3_2_5_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.l suffix2833 = some suffix2834 := by decide +kernel

private theorem ok_root_3_2_5_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.l T3_3.l.l T4_2.r.r T5_5.r.r suffix2834 = some suffix2834 := by decide +kernel

private theorem ok_root_3_2_5_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.l suffix2834 = some suffix2835 := by decide +kernel

private theorem ok_root_3_2_5_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.l T5_5.r.r suffix2835 = some suffix2836 := by decide +kernel

private theorem ok_root_3_2_5_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.l suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_3_2_5_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.l.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.l T3_3.l.r T4_2.r.r T5_5.r.r suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_3_2_5_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.l suffix2838 = some suffix2856 := by decide +kernel

private theorem ok_root_3_2_5_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.l T5_5.r.r suffix2856 = some suffix2857 := by decide +kernel

private theorem ok_root_3_2_5_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.l suffix2857 = some suffix2868 := by decide +kernel

private theorem ok_root_3_2_5_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.l.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.r T3_3.l.l T4_2.r.r T5_5.r.r suffix2868 = some suffix2869 := by decide +kernel

private theorem ok_root_3_2_5_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.l suffix2869 = some suffix2901 := by decide +kernel

private theorem ok_root_3_2_5_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.l.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.l T5_5.r.r suffix2901 = some suffix2902 := by decide +kernel

private theorem ok_root_3_2_5_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.l.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.l suffix2902 = some suffix2934 := by decide +kernel

private theorem ok_root_3_2_5_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.r.r.v).add T3_3.l.r.v).add T4_2.r.r.v).add T5_5.r.r.v) T1_1.l.r T2_9.r.r T3_3.l.r T4_2.r.r T5_5.r.r suffix2934 = some suffix2935 := by decide +kernel

private theorem ok_root_3_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_3.l T4_2.r T5_5.r suffix2539 = some suffix2935 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_9.r T3_3.l T4_2.r T5_5.r suffix2540 = some suffix2935
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
            · exact ok_root_3_2_5_b11_b0
            · exact ok_root_3_2_5_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_3_2_5_b11_b2
            · exact ok_root_3_2_5_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2618)
            · exact ok_root_3_2_5_b11_b4
            · exact ok_root_3_2_5_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_3_2_5_b11_b6
            · exact ok_root_3_2_5_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
            · exact ok_root_3_2_5_b11_b8
            · exact ok_root_3_2_5_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2705)
            · exact ok_root_3_2_5_b11_b10
            · exact ok_root_3_2_5_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_3_2_5_b11_b12
            · exact ok_root_3_2_5_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
            · exact ok_root_3_2_5_b11_b14
            · exact ok_root_3_2_5_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
            · exact ok_root_3_2_5_b11_b16
            · exact ok_root_3_2_5_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_3_2_5_b11_b18
            · exact ok_root_3_2_5_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
            · exact ok_root_3_2_5_b11_b20
            · exact ok_root_3_2_5_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
            · exact ok_root_3_2_5_b11_b22
            · exact ok_root_3_2_5_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_3_2_5_b11_b24
            · exact ok_root_3_2_5_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2868)
            · exact ok_root_3_2_5_b11_b26
            · exact ok_root_3_2_5_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_3_2_5_b11_b28
            · exact ok_root_3_2_5_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
            · exact ok_root_3_2_5_b11_b30
            · exact ok_root_3_2_5_b11_b31

private theorem ok_root_3_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_3.r T4_2.l T5_5.l suffix2935 = some suffix3003 := by decide +kernel

private theorem ok_root_3_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_3.r T4_2.l T5_5.r suffix3003 = some suffix3052 := by decide +kernel

private theorem ok_root_3_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_3.r T4_2.r T5_5.l suffix3052 = some suffix3165 := by decide +kernel

private theorem ok_root_3_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_3.r T4_2.r T5_5.r suffix3165 = some suffix3288 := by decide +kernel

private theorem ok_root_3_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_3.l T4_2.l T5_5.l suffix3288 = some suffix3288 := by decide +kernel

private theorem ok_root_3_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_3.l T4_2.l T5_5.r suffix3288 = some suffix3288 := by decide +kernel

private theorem ok_root_3_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_3.l T4_2.r T5_5.l suffix3288 = some suffix3289 := by decide +kernel

private theorem ok_root_3_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.l T3_3.l T4_2.r T5_5.r suffix3289 = some suffix3289 := by decide +kernel

private theorem ok_root_3_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_3.r T4_2.l T5_5.l suffix3289 = some suffix3289 := by decide +kernel

private theorem ok_root_3_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_3.r T4_2.l T5_5.r suffix3289 = some suffix3289 := by decide +kernel

private theorem ok_root_3_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_3.r T4_2.r T5_5.l suffix3289 = some suffix3290 := by decide +kernel

private theorem ok_root_3_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.l T3_3.r T4_2.r T5_5.r suffix3290 = some suffix3291 := by decide +kernel

private theorem ok_root_3_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.r T3_3.l T4_2.l T5_5.l suffix3291 = some suffix3292 := by decide +kernel

private theorem ok_root_3_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.r T3_3.l T4_2.l T5_5.r suffix3292 = some suffix3293 := by decide +kernel

private theorem ok_root_3_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.r T3_3.l T4_2.r T5_5.l suffix3293 = some suffix3294 := by decide +kernel

private theorem ok_root_3_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.r T3_3.l T4_2.r T5_5.r suffix3294 = some suffix3299 := by decide +kernel

private theorem ok_root_3_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.r T3_3.r T4_2.l T5_5.l suffix3299 = some suffix3300 := by decide +kernel

private theorem ok_root_3_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.r T3_3.r T4_2.l T5_5.r suffix3300 = some suffix3301 := by decide +kernel

private theorem ok_root_3_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.r T3_3.r T4_2.r T5_5.l suffix3301 = some suffix3302 := by decide +kernel

private theorem ok_root_3_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_3.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.r T2_9.r T3_3.r T4_2.r T5_5.r suffix3302 = some suffix3311 := by decide +kernel

private theorem ok_root_3_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_3.v).add T4_2.v).add T5_5.v) T1_1 T2_9 T3_3 T4_2 T5_5 suffix1641 = some suffix3311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_9 T3_3 T4_2 T5_5 suffix1642 = some suffix3311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_3_2_5_b0
            · exact ok_root_3_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1685)
            · exact ok_root_3_2_5_b2
            · exact ok_root_3_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1693)
            · exact ok_root_3_2_5_b4
            · exact ok_root_3_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_3_2_5_b6
            · exact ok_root_3_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
            · exact ok_root_3_2_5_b8
            · exact ok_root_3_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_3_2_5_b10
            · exact ok_root_3_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
            · exact ok_root_3_2_5_b12
            · exact ok_root_3_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3165)
            · exact ok_root_3_2_5_b14
            · exact ok_root_3_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3288)
            · exact ok_root_3_2_5_b16
            · exact ok_root_3_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
            · exact ok_root_3_2_5_b18
            · exact ok_root_3_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3289)
            · exact ok_root_3_2_5_b20
            · exact ok_root_3_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3290)
            · exact ok_root_3_2_5_b22
            · exact ok_root_3_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3292)
            · exact ok_root_3_2_5_b24
            · exact ok_root_3_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_3_2_5_b26
            · exact ok_root_3_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
            · exact ok_root_3_2_5_b28
            · exact ok_root_3_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
            · exact ok_root_3_2_5_b30
            · exact ok_root_3_2_5_b31

private theorem ok_root_3_2_6 : run_root_3_2 T5_6 suffix3311 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2_7 : run_root_3_2 T5_7 suffix3326 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2_8 : run_root_3_2 T5_8 suffix3326 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2_9 : run_root_3_2 T5_9 suffix3326 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix3326 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix3326 = some suffix3326 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix1610 = some suffix3326 := by
  have h12 : allH [] run_root_3_2 suffix3326 = some suffix3326 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3326 = some suffix3384 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3384 = some suffix3395 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix3395 = some suffix3401 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix3401 = some suffix3402 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3402 = some suffix3402 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix3402 = some suffix3404 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix3404 = some suffix3404 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix3404 = some suffix3404 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix3404 = some suffix3404 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix1602 = some suffix3404 := by
  have h12 : allH [] run_root_3 suffix3404 = some suffix3404 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix3404 = some suffix3442 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix3442 = some suffix3452 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3452 = some suffix3471 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_7.v).add v.v) T1_1 T2_9 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix3471 = some suffix3488 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix3488 = some suffix3493 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix3493 = some suffix3495 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix3495 = some suffix3495 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix3495 = some suffix3496 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix3496 = some suffix3523 := by decide +kernel

private noncomputable def run_root_7_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_7.v).add T4_10.v).add v.v) T1_1 T2_9 T3_7 T4_10 v

private theorem ok_root_7_10_0 : run_root_7_10 T5_0 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_1 : run_root_7_10 T5_1 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_2 : run_root_7_10 T5_2 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_3 : run_root_7_10 T5_3 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_4 : run_root_7_10 T5_4 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_5 : run_root_7_10 T5_5 suffix3523 = some suffix3523 := by decide +kernel

private theorem ok_root_7_10_6 : run_root_7_10 T5_6 suffix3523 = some suffix3567 := by decide +kernel

private theorem ok_root_7_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_7.l T4_10.l T5_7.l suffix3568 = some suffix3681 := by decide +kernel

private theorem ok_root_7_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.l T4_10.l T5_7.r suffix3681 = some suffix3693 := by decide +kernel

private theorem ok_root_7_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_7.l T4_10.r T5_7.l suffix3693 = some suffix3778 := by decide +kernel

private theorem ok_root_7_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.l T4_10.r T5_7.r suffix3778 = some suffix3785 := by decide +kernel

private theorem ok_root_7_10_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_7.r T4_10.l T5_7.l suffix3785 = some suffix4022 := by decide +kernel

private theorem ok_root_7_10_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.r T4_10.l T5_7.r suffix4022 = some suffix4069 := by decide +kernel

private theorem ok_root_7_10_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l suffix4070 = some suffix4099 := by decide +kernel

private theorem ok_root_7_10_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r suffix4099 = some suffix4128 := by decide +kernel

private theorem ok_root_7_10_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l suffix4128 = some suffix4129 := by decide +kernel

private theorem ok_root_7_10_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r suffix4129 = some suffix4148 := by decide +kernel

private theorem ok_root_7_10_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l suffix4148 = some suffix4149 := by decide +kernel

private theorem ok_root_7_10_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r suffix4149 = some suffix4164 := by decide +kernel

private theorem ok_root_7_10_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_7_10_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r suffix4165 = some suffix4175 := by decide +kernel

private theorem ok_root_7_10_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_7_10_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r suffix4176 = some suffix4177 := by decide +kernel

private theorem ok_root_7_10_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l suffix4177 = some suffix4178 := by decide +kernel

private theorem ok_root_7_10_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r suffix4178 = some suffix4179 := by decide +kernel

private theorem ok_root_7_10_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l suffix4179 = some suffix4180 := by decide +kernel

private theorem ok_root_7_10_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r suffix4180 = some suffix4181 := by decide +kernel

private theorem ok_root_7_10_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix4181 = some suffix4181 := by decide +kernel

private theorem ok_root_7_10_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r suffix4181 = some suffix4182 := by decide +kernel

private theorem ok_root_7_10_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l suffix4182 = some suffix4215 := by decide +kernel

private theorem ok_root_7_10_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r suffix4215 = some suffix4248 := by decide +kernel

private theorem ok_root_7_10_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l suffix4248 = some suffix4270 := by decide +kernel

private theorem ok_root_7_10_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r suffix4270 = some suffix4303 := by decide +kernel

private theorem ok_root_7_10_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l suffix4303 = some suffix4304 := by decide +kernel

private theorem ok_root_7_10_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r suffix4304 = some suffix4337 := by decide +kernel

private theorem ok_root_7_10_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l suffix4337 = some suffix4338 := by decide +kernel

private theorem ok_root_7_10_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r suffix4338 = some suffix4371 := by decide +kernel

private theorem ok_root_7_10_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l suffix4371 = some suffix4372 := by decide +kernel

private theorem ok_root_7_10_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r suffix4372 = some suffix4373 := by decide +kernel

private theorem ok_root_7_10_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l suffix4373 = some suffix4374 := by decide +kernel

private theorem ok_root_7_10_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r suffix4374 = some suffix4375 := by decide +kernel

private theorem ok_root_7_10_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l suffix4375 = some suffix4376 := by decide +kernel

private theorem ok_root_7_10_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_7_10_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix4377 = some suffix4378 := by decide +kernel

private theorem ok_root_7_10_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r suffix4378 = some suffix4379 := by decide +kernel

private theorem ok_root_7_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.l suffix4069 = some suffix4379 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.l suffix4070 = some suffix4379
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4182)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_7_10_7_b6_b0
            · exact ok_root_7_10_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_7_10_7_b6_b2
            · exact ok_root_7_10_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
            · exact ok_root_7_10_7_b6_b4
            · exact ok_root_7_10_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_7_10_7_b6_b6
            · exact ok_root_7_10_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
            · exact ok_root_7_10_7_b6_b8
            · exact ok_root_7_10_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
            · exact ok_root_7_10_7_b6_b10
            · exact ok_root_7_10_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_7_10_7_b6_b12
            · exact ok_root_7_10_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
            · exact ok_root_7_10_7_b6_b14
            · exact ok_root_7_10_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_7_10_7_b6_b16
            · exact ok_root_7_10_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
            · exact ok_root_7_10_7_b6_b18
            · exact ok_root_7_10_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4304)
            · exact ok_root_7_10_7_b6_b20
            · exact ok_root_7_10_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_7_10_7_b6_b22
            · exact ok_root_7_10_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_7_10_7_b6_b24
            · exact ok_root_7_10_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4374)
            · exact ok_root_7_10_7_b6_b26
            · exact ok_root_7_10_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_7_10_7_b6_b28
            · exact ok_root_7_10_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_7_10_7_b6_b30
            · exact ok_root_7_10_7_b6_b31

private theorem ok_root_7_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.r suffix4379 = some suffix4532 := by decide +kernel

private theorem ok_root_7_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.l suffix4532 = some suffix4533 := by decide +kernel

private theorem ok_root_7_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.r suffix4533 = some suffix4533 := by decide +kernel

private theorem ok_root_7_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.l suffix4533 = some suffix4534 := by decide +kernel

private theorem ok_root_7_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.r suffix4534 = some suffix4535 := by decide +kernel

private theorem ok_root_7_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.l suffix4535 = some suffix4536 := by decide +kernel

private theorem ok_root_7_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.r suffix4536 = some suffix4537 := by decide +kernel

private theorem ok_root_7_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.l suffix4537 = some suffix4538 := by decide +kernel

private theorem ok_root_7_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.r suffix4538 = some suffix4543 := by decide +kernel

private theorem ok_root_7_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.l suffix4543 = some suffix4604 := by decide +kernel

private theorem ok_root_7_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.r suffix4604 = some suffix4611 := by decide +kernel

private theorem ok_root_7_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.l suffix4611 = some suffix4643 := by decide +kernel

private theorem ok_root_7_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.r suffix4643 = some suffix4652 := by decide +kernel

private theorem ok_root_7_10_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix4653 = some suffix4673 := by decide +kernel

private theorem ok_root_7_10_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix4673 = some suffix4698 := by decide +kernel

private theorem ok_root_7_10_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix4698 = some suffix4729 := by decide +kernel

private theorem ok_root_7_10_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix4729 = some suffix4762 := by decide +kernel

private theorem ok_root_7_10_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix4762 = some suffix4763 := by decide +kernel

private theorem ok_root_7_10_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix4763 = some suffix4787 := by decide +kernel

private theorem ok_root_7_10_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix4787 = some suffix4788 := by decide +kernel

private theorem ok_root_7_10_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix4788 = some suffix4821 := by decide +kernel

private theorem ok_root_7_10_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix4821 = some suffix4821 := by decide +kernel

private theorem ok_root_7_10_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix4821 = some suffix4822 := by decide +kernel

private theorem ok_root_7_10_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix4822 = some suffix4823 := by decide +kernel

private theorem ok_root_7_10_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix4823 = some suffix4839 := by decide +kernel

private theorem ok_root_7_10_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix4839 = some suffix4839 := by decide +kernel

private theorem ok_root_7_10_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix4839 = some suffix4840 := by decide +kernel

private theorem ok_root_7_10_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix4840 = some suffix4841 := by decide +kernel

private theorem ok_root_7_10_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix4841 = some suffix4842 := by decide +kernel

private theorem ok_root_7_10_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix4842 = some suffix4847 := by decide +kernel

private theorem ok_root_7_10_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix4847 = some suffix4863 := by decide +kernel

private theorem ok_root_7_10_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix4863 = some suffix4874 := by decide +kernel

private theorem ok_root_7_10_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix4874 = some suffix4904 := by decide +kernel

private theorem ok_root_7_10_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix4904 = some suffix4905 := by decide +kernel

private theorem ok_root_7_10_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix4905 = some suffix4918 := by decide +kernel

private theorem ok_root_7_10_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix4918 = some suffix4919 := by decide +kernel

private theorem ok_root_7_10_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix4919 = some suffix4951 := by decide +kernel

private theorem ok_root_7_10_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix4951 = some suffix4951 := by decide +kernel

private theorem ok_root_7_10_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix4951 = some suffix4952 := by decide +kernel

private theorem ok_root_7_10_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix4952 = some suffix4952 := by decide +kernel

private theorem ok_root_7_10_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix4952 = some suffix4953 := by decide +kernel

private theorem ok_root_7_10_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix4953 = some suffix4953 := by decide +kernel

private theorem ok_root_7_10_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix4953 = some suffix4954 := by decide +kernel

private theorem ok_root_7_10_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix4954 = some suffix4955 := by decide +kernel

private theorem ok_root_7_10_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix4955 = some suffix4956 := by decide +kernel

private theorem ok_root_7_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.l suffix4652 = some suffix4956 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.l suffix4653 = some suffix4956
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
            · exact ok_root_7_10_7_b20_b0
            · exact ok_root_7_10_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
            · exact ok_root_7_10_7_b20_b2
            · exact ok_root_7_10_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_7_10_7_b20_b4
            · exact ok_root_7_10_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
            · exact ok_root_7_10_7_b20_b6
            · exact ok_root_7_10_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_7_10_7_b20_b8
            · exact ok_root_7_10_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_7_10_7_b20_b10
            · exact ok_root_7_10_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
            · exact ok_root_7_10_7_b20_b12
            · exact ok_root_7_10_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4841)
            · exact ok_root_7_10_7_b20_b14
            · exact ok_root_7_10_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_7_10_7_b20_b16
            · exact ok_root_7_10_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
            · exact ok_root_7_10_7_b20_b18
            · exact ok_root_7_10_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
            · exact ok_root_7_10_7_b20_b20
            · exact ok_root_7_10_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_7_10_7_b20_b22
            · exact ok_root_7_10_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
            · exact ok_root_7_10_7_b20_b24
            · exact ok_root_7_10_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
            · exact ok_root_7_10_7_b20_b26
            · exact ok_root_7_10_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_7_10_7_b20_b28
            · exact ok_root_7_10_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_7_10_7_b20_b30
            · exact ok_root_7_10_7_b20_b31

private theorem ok_root_7_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.r suffix4956 = some suffix5137 := by decide +kernel

private theorem ok_root_7_10_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l suffix5138 = some suffix5165 := by decide +kernel

private theorem ok_root_7_10_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r suffix5165 = some suffix5198 := by decide +kernel

private theorem ok_root_7_10_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l suffix5198 = some suffix5214 := by decide +kernel

private theorem ok_root_7_10_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r suffix5214 = some suffix5246 := by decide +kernel

private theorem ok_root_7_10_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l suffix5246 = some suffix5247 := by decide +kernel

private theorem ok_root_7_10_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r suffix5247 = some suffix5280 := by decide +kernel

private theorem ok_root_7_10_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l suffix5280 = some suffix5281 := by decide +kernel

private theorem ok_root_7_10_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r suffix5281 = some suffix5314 := by decide +kernel

private theorem ok_root_7_10_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_7_10_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r suffix5315 = some suffix5335 := by decide +kernel

private theorem ok_root_7_10_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l suffix5335 = some suffix5336 := by decide +kernel

private theorem ok_root_7_10_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r suffix5336 = some suffix5349 := by decide +kernel

private theorem ok_root_7_10_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l suffix5349 = some suffix5350 := by decide +kernel

private theorem ok_root_7_10_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r suffix5350 = some suffix5351 := by decide +kernel

private theorem ok_root_7_10_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix5351 = some suffix5352 := by decide +kernel

private theorem ok_root_7_10_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r suffix5352 = some suffix5353 := by decide +kernel

private theorem ok_root_7_10_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l suffix5353 = some suffix5354 := by decide +kernel

private theorem ok_root_7_10_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r suffix5354 = some suffix5377 := by decide +kernel

private theorem ok_root_7_10_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l suffix5377 = some suffix5378 := by decide +kernel

private theorem ok_root_7_10_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r suffix5378 = some suffix5379 := by decide +kernel

private theorem ok_root_7_10_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l suffix5379 = some suffix5380 := by decide +kernel

private theorem ok_root_7_10_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r suffix5380 = some suffix5413 := by decide +kernel

private theorem ok_root_7_10_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l suffix5413 = some suffix5414 := by decide +kernel

private theorem ok_root_7_10_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r suffix5414 = some suffix5415 := by decide +kernel

private theorem ok_root_7_10_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l suffix5415 = some suffix5415 := by decide +kernel

private theorem ok_root_7_10_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r suffix5415 = some suffix5418 := by decide +kernel

private theorem ok_root_7_10_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l suffix5418 = some suffix5418 := by decide +kernel

private theorem ok_root_7_10_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r suffix5418 = some suffix5419 := by decide +kernel

private theorem ok_root_7_10_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l suffix5419 = some suffix5420 := by decide +kernel

private theorem ok_root_7_10_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r suffix5420 = some suffix5421 := by decide +kernel

private theorem ok_root_7_10_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix5421 = some suffix5422 := by decide +kernel

private theorem ok_root_7_10_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r suffix5422 = some suffix5423 := by decide +kernel

private theorem ok_root_7_10_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.r T4_10.r T5_7.l suffix5137 = some suffix5423 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_9.l T3_7.r T4_10.r T5_7.l suffix5138 = some suffix5423
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5165)
            · exact ok_root_7_10_7_b22_b0
            · exact ok_root_7_10_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_7_10_7_b22_b2
            · exact ok_root_7_10_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
            · exact ok_root_7_10_7_b22_b4
            · exact ok_root_7_10_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5281)
            · exact ok_root_7_10_7_b22_b6
            · exact ok_root_7_10_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_7_10_7_b22_b8
            · exact ok_root_7_10_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_7_10_7_b22_b10
            · exact ok_root_7_10_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5350)
            · exact ok_root_7_10_7_b22_b12
            · exact ok_root_7_10_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_7_10_7_b22_b14
            · exact ok_root_7_10_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5379)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5354)
            · exact ok_root_7_10_7_b22_b16
            · exact ok_root_7_10_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5378)
            · exact ok_root_7_10_7_b22_b18
            · exact ok_root_7_10_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5380)
            · exact ok_root_7_10_7_b22_b20
            · exact ok_root_7_10_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_7_10_7_b22_b22
            · exact ok_root_7_10_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
            · exact ok_root_7_10_7_b22_b24
            · exact ok_root_7_10_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5418)
            · exact ok_root_7_10_7_b22_b26
            · exact ok_root_7_10_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5420)
            · exact ok_root_7_10_7_b22_b28
            · exact ok_root_7_10_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5422)
            · exact ok_root_7_10_7_b22_b30
            · exact ok_root_7_10_7_b22_b31

private theorem ok_root_7_10_7_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.r.l suffix5424 = some suffix5457 := by decide +kernel

private theorem ok_root_7_10_7_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.r.r suffix5457 = some suffix5458 := by decide +kernel

private theorem ok_root_7_10_7_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.r.l suffix5458 = some suffix5483 := by decide +kernel

private theorem ok_root_7_10_7_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.r.r suffix5483 = some suffix5484 := by decide +kernel

private theorem ok_root_7_10_7_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.r.l suffix5484 = some suffix5517 := by decide +kernel

private theorem ok_root_7_10_7_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.r.r suffix5517 = some suffix5518 := by decide +kernel

private theorem ok_root_7_10_7_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.r.l suffix5518 = some suffix5551 := by decide +kernel

private theorem ok_root_7_10_7_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.r.r suffix5551 = some suffix5552 := by decide +kernel

private theorem ok_root_7_10_7_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.r.l suffix5552 = some suffix5576 := by decide +kernel

private theorem ok_root_7_10_7_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.r.r suffix5576 = some suffix5577 := by decide +kernel

private theorem ok_root_7_10_7_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.r.l suffix5577 = some suffix5578 := by decide +kernel

private theorem ok_root_7_10_7_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.r.r suffix5578 = some suffix5579 := by decide +kernel

private theorem ok_root_7_10_7_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.r.l suffix5579 = some suffix5608 := by decide +kernel

private theorem ok_root_7_10_7_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.r.r suffix5608 = some suffix5613 := by decide +kernel

private theorem ok_root_7_10_7_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.r.l suffix5613 = some suffix5644 := by decide +kernel

private theorem ok_root_7_10_7_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.r.r suffix5644 = some suffix5645 := by decide +kernel

private theorem ok_root_7_10_7_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.r.l suffix5645 = some suffix5673 := by decide +kernel

private theorem ok_root_7_10_7_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.l T5_7.r.r suffix5673 = some suffix5674 := by decide +kernel

private theorem ok_root_7_10_7_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.r.l suffix5674 = some suffix5675 := by decide +kernel

private theorem ok_root_7_10_7_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.r.r T5_7.r.r suffix5675 = some suffix5676 := by decide +kernel

private theorem ok_root_7_10_7_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.r.l suffix5676 = some suffix5709 := by decide +kernel

private theorem ok_root_7_10_7_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.l T5_7.r.r suffix5709 = some suffix5710 := by decide +kernel

private theorem ok_root_7_10_7_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.r.l suffix5710 = some suffix5711 := by decide +kernel

private theorem ok_root_7_10_7_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.r.r T5_7.r.r suffix5711 = some suffix5712 := by decide +kernel

private theorem ok_root_7_10_7_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.r.l suffix5712 = some suffix5713 := by decide +kernel

private theorem ok_root_7_10_7_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.l T5_7.r.r suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_7_10_7_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.r.l suffix5714 = some suffix5715 := by decide +kernel

private theorem ok_root_7_10_7_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.r.r T5_7.r.r suffix5715 = some suffix5716 := by decide +kernel

private theorem ok_root_7_10_7_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.r.l suffix5716 = some suffix5717 := by decide +kernel

private theorem ok_root_7_10_7_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.l T5_7.r.r suffix5717 = some suffix5718 := by decide +kernel

private theorem ok_root_7_10_7_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.r.l suffix5718 = some suffix5719 := by decide +kernel

private theorem ok_root_7_10_7_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.r.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.r.r suffix5719 = some suffix5720 := by decide +kernel

private theorem ok_root_7_10_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.r T4_10.r T5_7.r suffix5423 = some suffix5720 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_9.l T3_7.r T4_10.r T5_7.r suffix5424 = some suffix5720
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5457)
            · exact ok_root_7_10_7_b23_b0
            · exact ok_root_7_10_7_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5483)
            · exact ok_root_7_10_7_b23_b2
            · exact ok_root_7_10_7_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
            · exact ok_root_7_10_7_b23_b4
            · exact ok_root_7_10_7_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
            · exact ok_root_7_10_7_b23_b6
            · exact ok_root_7_10_7_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
            · exact ok_root_7_10_7_b23_b8
            · exact ok_root_7_10_7_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_7_10_7_b23_b10
            · exact ok_root_7_10_7_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5608)
            · exact ok_root_7_10_7_b23_b12
            · exact ok_root_7_10_7_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5644)
            · exact ok_root_7_10_7_b23_b14
            · exact ok_root_7_10_7_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
            · exact ok_root_7_10_7_b23_b16
            · exact ok_root_7_10_7_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5675)
            · exact ok_root_7_10_7_b23_b18
            · exact ok_root_7_10_7_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
            · exact ok_root_7_10_7_b23_b20
            · exact ok_root_7_10_7_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
            · exact ok_root_7_10_7_b23_b22
            · exact ok_root_7_10_7_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
            · exact ok_root_7_10_7_b23_b24
            · exact ok_root_7_10_7_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
            · exact ok_root_7_10_7_b23_b26
            · exact ok_root_7_10_7_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5717)
            · exact ok_root_7_10_7_b23_b28
            · exact ok_root_7_10_7_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5719)
            · exact ok_root_7_10_7_b23_b30
            · exact ok_root_7_10_7_b23_b31

private theorem ok_root_7_10_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_7.l T4_10.l T5_7.l suffix5720 = some suffix5720 := by decide +kernel

private theorem ok_root_7_10_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_7.l T4_10.l T5_7.r suffix5720 = some suffix5721 := by decide +kernel

private theorem ok_root_7_10_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_7.l T4_10.r T5_7.l suffix5721 = some suffix5722 := by decide +kernel

private theorem ok_root_7_10_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_7.l T4_10.r T5_7.r suffix5722 = some suffix5723 := by decide +kernel

private theorem ok_root_7_10_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_7.r T4_10.l T5_7.l suffix5723 = some suffix5724 := by decide +kernel

private theorem ok_root_7_10_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_7.r T4_10.l T5_7.r suffix5724 = some suffix5725 := by decide +kernel

private theorem ok_root_7_10_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_7.r T4_10.r T5_7.l suffix5725 = some suffix5732 := by decide +kernel

private theorem ok_root_7_10_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_7.r T4_10.r T5_7.r suffix5732 = some suffix5748 := by decide +kernel

private theorem ok_root_7_10_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_7.v).add T4_10.v).add T5_7.v) T1_1 T2_9 T3_7 T4_10 T5_7 suffix3567 = some suffix5748 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_9 T3_7 T4_10 T5_7 suffix3568 = some suffix5748
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4532)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3681)
            · exact ok_root_7_10_7_b0
            · exact ok_root_7_10_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
            · exact ok_root_7_10_7_b2
            · exact ok_root_7_10_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
            · exact ok_root_7_10_7_b4
            · exact ok_root_7_10_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4379)
            · exact ok_root_7_10_7_b6
            · exact ok_root_7_10_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_7_10_7_b8
            · exact ok_root_7_10_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4534)
            · exact ok_root_7_10_7_b10
            · exact ok_root_7_10_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4536)
            · exact ok_root_7_10_7_b12
            · exact ok_root_7_10_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4538)
            · exact ok_root_7_10_7_b14
            · exact ok_root_7_10_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
            · exact ok_root_7_10_7_b16
            · exact ok_root_7_10_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4643)
            · exact ok_root_7_10_7_b18
            · exact ok_root_7_10_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_7_10_7_b20
            · exact ok_root_7_10_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5423)
            · exact ok_root_7_10_7_b22
            · exact ok_root_7_10_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5720)
            · exact ok_root_7_10_7_b24
            · exact ok_root_7_10_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5722)
            · exact ok_root_7_10_7_b26
            · exact ok_root_7_10_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5724)
            · exact ok_root_7_10_7_b28
            · exact ok_root_7_10_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5732)
            · exact ok_root_7_10_7_b30
            · exact ok_root_7_10_7_b31

private theorem ok_root_7_10_8 : run_root_7_10 T5_8 suffix5748 = some suffix5754 := by decide +kernel

private theorem ok_root_7_10_9 : run_root_7_10 T5_9 suffix5754 = some suffix5754 := by decide +kernel

private theorem ok_root_7_10_10 : run_root_7_10 T5_10 suffix5754 = some suffix5754 := by decide +kernel

private theorem ok_root_7_10_11 : run_root_7_10 T5_11 suffix5754 = some suffix5754 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3523 = some suffix5754 := by
  have h12 : allH [] run_root_7_10 suffix5754 = some suffix5754 := rfl
  have h11 := prepend (f := run_root_7_10) ok_root_7_10_11 h12
  have h10 := prepend (f := run_root_7_10) ok_root_7_10_10 h11
  have h9 := prepend (f := run_root_7_10) ok_root_7_10_9 h10
  have h8 := prepend (f := run_root_7_10) ok_root_7_10_8 h9
  have h7 := prepend (f := run_root_7_10) ok_root_7_10_7 h8
  have h6 := prepend (f := run_root_7_10) ok_root_7_10_6 h7
  have h5 := prepend (f := run_root_7_10) ok_root_7_10_5 h6
  have h4 := prepend (f := run_root_7_10) ok_root_7_10_4 h5
  have h3 := prepend (f := run_root_7_10) ok_root_7_10_3 h4
  have h2 := prepend (f := run_root_7_10) ok_root_7_10_2 h3
  have h1 := prepend (f := run_root_7_10) ok_root_7_10_1 h2
  have h0 := prepend (f := run_root_7_10) ok_root_7_10_0 h1
  exact h0

private theorem ok_root_7_11 : run_root_7 T4_11 suffix5754 = some suffix5830 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3471 = some suffix5830 := by
  have h12 : allH [] run_root_7 suffix5830 = some suffix5830 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix5830 = some suffix5985 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix5985 = some suffix6012 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix6012 = some suffix6036 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix6036 = some suffix6041 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_9.v) T1_1 T2_9 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_09

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_9 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_9 L3 L4 L5 hs_1_9 = true := by
  rw [Replay01_09.original]
  exact Replay01_09.checked
#print axioms sub2_1_9
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_9 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
