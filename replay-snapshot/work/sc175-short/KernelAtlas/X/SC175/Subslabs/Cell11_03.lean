import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_03
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_3.v).add v.v) T1_11 T2_3 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_1.v).add v.v) T1_11 T2_3 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix26 = some suffix29 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix29 = some suffix177 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix177 = some suffix286 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix286 = some suffix287 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix287 = some suffix287 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix26 = some suffix287 := by
  have h12 : allH [] run_root_1 suffix287 = some suffix287 := rfl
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

private theorem ok_root_2 : run_root T3_2 suffix287 = some suffix313 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix313 = some suffix352 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add v.v) T1_11 T2_3 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix352 = some suffix377 := by decide +kernel

private noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add v.v) T1_11 T2_3 T3_4 T4_1 v

private theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix377 = some suffix377 := by decide +kernel

private theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix377 = some suffix377 := by decide +kernel

private theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix377 = some suffix377 := by decide +kernel

private theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix377 = some suffix378 := by decide +kernel

private theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.l suffix379 = some suffix381 := by decide +kernel

private theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.r suffix381 = some suffix499 := by decide +kernel

private theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.l suffix499 = some suffix500 := by decide +kernel

private theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.r suffix500 = some suffix641 := by decide +kernel

private theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.l suffix641 = some suffix642 := by decide +kernel

private theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.r suffix642 = some suffix755 := by decide +kernel

private theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.l suffix755 = some suffix756 := by decide +kernel

private theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.r suffix756 = some suffix893 := by decide +kernel

private theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.l suffix893 = some suffix894 := by decide +kernel

private theorem ok_root_4_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.r suffix894 = some suffix931 := by decide +kernel

private theorem ok_root_4_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.l suffix931 = some suffix931 := by decide +kernel

private theorem ok_root_4_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.r suffix931 = some suffix1002 := by decide +kernel

private theorem ok_root_4_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.l suffix1002 = some suffix1003 := by decide +kernel

private theorem ok_root_4_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.r suffix1003 = some suffix1050 := by decide +kernel

private theorem ok_root_4_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.l suffix1050 = some suffix1050 := by decide +kernel

private theorem ok_root_4_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.r suffix1050 = some suffix1135 := by decide +kernel

private theorem ok_root_4_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.l suffix1135 = some suffix1135 := by decide +kernel

private theorem ok_root_4_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.r suffix1135 = some suffix1136 := by decide +kernel

private theorem ok_root_4_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.l suffix1136 = some suffix1136 := by decide +kernel

private theorem ok_root_4_1_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.r suffix1136 = some suffix1137 := by decide +kernel

private theorem ok_root_4_1_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.l suffix1137 = some suffix1137 := by decide +kernel

private theorem ok_root_4_1_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.r suffix1137 = some suffix1138 := by decide +kernel

private theorem ok_root_4_1_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.l suffix1138 = some suffix1138 := by decide +kernel

private theorem ok_root_4_1_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.r suffix1138 = some suffix1139 := by decide +kernel

private theorem ok_root_4_1_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.l suffix1139 = some suffix1139 := by decide +kernel

private theorem ok_root_4_1_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.r suffix1139 = some suffix1140 := by decide +kernel

private theorem ok_root_4_1_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.l suffix1140 = some suffix1140 := by decide +kernel

private theorem ok_root_4_1_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.r suffix1140 = some suffix1141 := by decide +kernel

private theorem ok_root_4_1_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.l suffix1141 = some suffix1141 := by decide +kernel

private theorem ok_root_4_1_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.r suffix1141 = some suffix1142 := by decide +kernel

private theorem ok_root_4_1_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.l suffix1142 = some suffix1142 := by decide +kernel

private theorem ok_root_4_1_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.r suffix1142 = some suffix1143 := by decide +kernel

private theorem ok_root_4_1_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_4.v) T1_11 T2_3 T3_4 T4_1 T5_4 suffix378 = some suffix1143 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_1 T5_4 suffix379 = some suffix1143
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_4_1_4_b0
            · exact ok_root_4_1_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_4_1_4_b2
            · exact ok_root_4_1_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_4_1_4_b4
            · exact ok_root_4_1_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_4_1_4_b6
            · exact ok_root_4_1_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_4_1_4_b8
            · exact ok_root_4_1_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_4_1_4_b10
            · exact ok_root_4_1_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_4_1_4_b12
            · exact ok_root_4_1_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_4_1_4_b14
            · exact ok_root_4_1_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_4_1_4_b16
            · exact ok_root_4_1_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_4_1_4_b18
            · exact ok_root_4_1_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_4_1_4_b20
            · exact ok_root_4_1_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_4_1_4_b22
            · exact ok_root_4_1_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
            · exact ok_root_4_1_4_b24
            · exact ok_root_4_1_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_4_1_4_b26
            · exact ok_root_4_1_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
            · exact ok_root_4_1_4_b28
            · exact ok_root_4_1_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_4_1_4_b30
            · exact ok_root_4_1_4_b31

private theorem ok_root_4_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.l suffix1144 = some suffix1212 := by decide +kernel

private theorem ok_root_4_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.r suffix1212 = some suffix1213 := by decide +kernel

private theorem ok_root_4_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.l suffix1213 = some suffix1393 := by decide +kernel

private theorem ok_root_4_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.r suffix1393 = some suffix1400 := by decide +kernel

private theorem ok_root_4_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.l suffix1400 = some suffix1449 := by decide +kernel

private theorem ok_root_4_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.r suffix1449 = some suffix1450 := by decide +kernel

private theorem ok_root_4_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.l suffix1450 = some suffix1576 := by decide +kernel

private theorem ok_root_4_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.r suffix1576 = some suffix1577 := by decide +kernel

private theorem ok_root_4_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.l suffix1577 = some suffix1686 := by decide +kernel

private theorem ok_root_4_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.r suffix1686 = some suffix1692 := by decide +kernel

private theorem ok_root_4_1_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix1693 = some suffix1718 := by decide +kernel

private theorem ok_root_4_1_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix1718 = some suffix1741 := by decide +kernel

private theorem ok_root_4_1_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix1741 = some suffix1763 := by decide +kernel

private theorem ok_root_4_1_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix1763 = some suffix1787 := by decide +kernel

private theorem ok_root_4_1_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix1787 = some suffix1820 := by decide +kernel

private theorem ok_root_4_1_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix1820 = some suffix1853 := by decide +kernel

private theorem ok_root_4_1_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix1853 = some suffix1886 := by decide +kernel

private theorem ok_root_4_1_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix1886 = some suffix1919 := by decide +kernel

private theorem ok_root_4_1_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix1919 = some suffix1920 := by decide +kernel

private theorem ok_root_4_1_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix1920 = some suffix1931 := by decide +kernel

private theorem ok_root_4_1_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix1931 = some suffix1932 := by decide +kernel

private theorem ok_root_4_1_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix1932 = some suffix1951 := by decide +kernel

private theorem ok_root_4_1_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix1951 = some suffix1982 := by decide +kernel

private theorem ok_root_4_1_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix1982 = some suffix2015 := by decide +kernel

private theorem ok_root_4_1_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix2015 = some suffix2040 := by decide +kernel

private theorem ok_root_4_1_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix2040 = some suffix2073 := by decide +kernel

private theorem ok_root_4_1_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix2073 = some suffix2074 := by decide +kernel

private theorem ok_root_4_1_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix2074 = some suffix2075 := by decide +kernel

private theorem ok_root_4_1_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix2075 = some suffix2076 := by decide +kernel

private theorem ok_root_4_1_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix2076 = some suffix2077 := by decide +kernel

private theorem ok_root_4_1_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix2077 = some suffix2101 := by decide +kernel

private theorem ok_root_4_1_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix2101 = some suffix2102 := by decide +kernel

private theorem ok_root_4_1_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.l suffix2102 = some suffix2103 := by decide +kernel

private theorem ok_root_4_1_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.l.r T4_1.r.r T5_5.l.r suffix2103 = some suffix2104 := by decide +kernel

private theorem ok_root_4_1_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.l suffix2104 = some suffix2105 := by decide +kernel

private theorem ok_root_4_1_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.l.l T4_1.r.l T5_5.l.r suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_4_1_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.l suffix2106 = some suffix2106 := by decide +kernel

private theorem ok_root_4_1_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.l.l T4_1.r.r T5_5.l.r suffix2106 = some suffix2107 := by decide +kernel

private theorem ok_root_4_1_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.l suffix2107 = some suffix2118 := by decide +kernel

private theorem ok_root_4_1_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.l.r T4_1.r.l T5_5.l.r suffix2118 = some suffix2119 := by decide +kernel

private theorem ok_root_4_1_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.l suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_4_1_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.l.r T4_1.r.r T5_5.l.r suffix2120 = some suffix2121 := by decide +kernel

private theorem ok_root_4_1_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_5.l suffix1692 = some suffix2121 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_3.r T3_4.l T4_1.r T5_5.l suffix1693 = some suffix2121
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_4_1_5_b10_b0
            · exact ok_root_4_1_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
            · exact ok_root_4_1_5_b10_b2
            · exact ok_root_4_1_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1820)
            · exact ok_root_4_1_5_b10_b4
            · exact ok_root_4_1_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1886)
            · exact ok_root_4_1_5_b10_b6
            · exact ok_root_4_1_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1920)
            · exact ok_root_4_1_5_b10_b8
            · exact ok_root_4_1_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
            · exact ok_root_4_1_5_b10_b10
            · exact ok_root_4_1_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
            · exact ok_root_4_1_5_b10_b12
            · exact ok_root_4_1_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2040)
            · exact ok_root_4_1_5_b10_b14
            · exact ok_root_4_1_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
            · exact ok_root_4_1_5_b10_b16
            · exact ok_root_4_1_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
            · exact ok_root_4_1_5_b10_b18
            · exact ok_root_4_1_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_4_1_5_b10_b20
            · exact ok_root_4_1_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_4_1_5_b10_b22
            · exact ok_root_4_1_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_4_1_5_b10_b24
            · exact ok_root_4_1_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_4_1_5_b10_b26
            · exact ok_root_4_1_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
            · exact ok_root_4_1_5_b10_b28
            · exact ok_root_4_1_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_4_1_5_b10_b30
            · exact ok_root_4_1_5_b10_b31

private theorem ok_root_4_1_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_5.r suffix2121 = some suffix2256 := by decide +kernel

private theorem ok_root_4_1_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_5.l suffix2256 = some suffix2392 := by decide +kernel

private theorem ok_root_4_1_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_5.r suffix2392 = some suffix2401 := by decide +kernel

private theorem ok_root_4_1_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.l suffix2402 = some suffix2435 := by decide +kernel

private theorem ok_root_4_1_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.r suffix2435 = some suffix2468 := by decide +kernel

private theorem ok_root_4_1_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.l suffix2468 = some suffix2501 := by decide +kernel

private theorem ok_root_4_1_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.r suffix2501 = some suffix2534 := by decide +kernel

private theorem ok_root_4_1_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.l suffix2534 = some suffix2535 := by decide +kernel

private theorem ok_root_4_1_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.r suffix2535 = some suffix2536 := by decide +kernel

private theorem ok_root_4_1_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.l suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_4_1_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.r suffix2537 = some suffix2538 := by decide +kernel

private theorem ok_root_4_1_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.l suffix2538 = some suffix2571 := by decide +kernel

private theorem ok_root_4_1_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.r suffix2571 = some suffix2604 := by decide +kernel

private theorem ok_root_4_1_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.l suffix2604 = some suffix2637 := by decide +kernel

private theorem ok_root_4_1_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.r suffix2637 = some suffix2670 := by decide +kernel

private theorem ok_root_4_1_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.l suffix2670 = some suffix2671 := by decide +kernel

private theorem ok_root_4_1_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.r suffix2671 = some suffix2672 := by decide +kernel

private theorem ok_root_4_1_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.l suffix2672 = some suffix2673 := by decide +kernel

private theorem ok_root_4_1_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.r suffix2673 = some suffix2674 := by decide +kernel

private theorem ok_root_4_1_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.l suffix2674 = some suffix2707 := by decide +kernel

private theorem ok_root_4_1_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.r.l T4_1.r.l T5_5.l.r suffix2707 = some suffix2739 := by decide +kernel

private theorem ok_root_4_1_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.l suffix2739 = some suffix2771 := by decide +kernel

private theorem ok_root_4_1_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.r.l T4_1.r.r T5_5.l.r suffix2771 = some suffix2772 := by decide +kernel

private theorem ok_root_4_1_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.l suffix2772 = some suffix2773 := by decide +kernel

private theorem ok_root_4_1_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.r.r T4_1.r.l T5_5.l.r suffix2773 = some suffix2774 := by decide +kernel

private theorem ok_root_4_1_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.l suffix2774 = some suffix2775 := by decide +kernel

private theorem ok_root_4_1_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.l.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.l T3_4.r.r T4_1.r.r T5_5.l.r suffix2775 = some suffix2776 := by decide +kernel

private theorem ok_root_4_1_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.l suffix2776 = some suffix2800 := by decide +kernel

private theorem ok_root_4_1_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.r.l T4_1.r.l T5_5.l.r suffix2800 = some suffix2833 := by decide +kernel

private theorem ok_root_4_1_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.l suffix2833 = some suffix2834 := by decide +kernel

private theorem ok_root_4_1_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.r.l T4_1.r.r T5_5.l.r suffix2834 = some suffix2835 := by decide +kernel

private theorem ok_root_4_1_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.l suffix2835 = some suffix2836 := by decide +kernel

private theorem ok_root_4_1_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.r.r T4_1.r.l T5_5.l.r suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_4_1_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.r T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.l suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_4_1_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_3.r.r.v).add T3_4.r.r.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.r T2_3.r.r T3_4.r.r T4_1.r.r T5_5.l.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_4_1_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_5.l suffix2401 = some suffix2839 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_3.r T3_4.r T4_1.r T5_5.l suffix2402 = some suffix2839
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2674)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_4_1_5_b14_b0
            · exact ok_root_4_1_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_4_1_5_b14_b2
            · exact ok_root_4_1_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
            · exact ok_root_4_1_5_b14_b4
            · exact ok_root_4_1_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_4_1_5_b14_b6
            · exact ok_root_4_1_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
            · exact ok_root_4_1_5_b14_b8
            · exact ok_root_4_1_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_4_1_5_b14_b10
            · exact ok_root_4_1_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2671)
            · exact ok_root_4_1_5_b14_b12
            · exact ok_root_4_1_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_4_1_5_b14_b14
            · exact ok_root_4_1_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_4_1_5_b14_b16
            · exact ok_root_4_1_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2771)
            · exact ok_root_4_1_5_b14_b18
            · exact ok_root_4_1_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2773)
            · exact ok_root_4_1_5_b14_b20
            · exact ok_root_4_1_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2775)
            · exact ok_root_4_1_5_b14_b22
            · exact ok_root_4_1_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2800)
            · exact ok_root_4_1_5_b14_b24
            · exact ok_root_4_1_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_4_1_5_b14_b26
            · exact ok_root_4_1_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_4_1_5_b14_b28
            · exact ok_root_4_1_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_4_1_5_b14_b30
            · exact ok_root_4_1_5_b14_b31

private theorem ok_root_4_1_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_5.r suffix2839 = some suffix2960 := by decide +kernel

private theorem ok_root_4_1_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.l suffix2960 = some suffix2961 := by decide +kernel

private theorem ok_root_4_1_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_5.r suffix2961 = some suffix2961 := by decide +kernel

private theorem ok_root_4_1_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.l suffix2961 = some suffix2962 := by decide +kernel

private theorem ok_root_4_1_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_5.r suffix2962 = some suffix2962 := by decide +kernel

private theorem ok_root_4_1_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.l suffix2962 = some suffix2963 := by decide +kernel

private theorem ok_root_4_1_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_5.r suffix2963 = some suffix2963 := by decide +kernel

private theorem ok_root_4_1_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.l suffix2963 = some suffix2964 := by decide +kernel

private theorem ok_root_4_1_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_5.r suffix2964 = some suffix2965 := by decide +kernel

private theorem ok_root_4_1_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.l suffix2965 = some suffix2966 := by decide +kernel

private theorem ok_root_4_1_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_5.r suffix2966 = some suffix2967 := by decide +kernel

private theorem ok_root_4_1_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.l suffix2967 = some suffix2974 := by decide +kernel

private theorem ok_root_4_1_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_5.r suffix2974 = some suffix2975 := by decide +kernel

private theorem ok_root_4_1_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.l suffix2975 = some suffix2982 := by decide +kernel

private theorem ok_root_4_1_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_5.r suffix2982 = some suffix2983 := by decide +kernel

private theorem ok_root_4_1_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.l suffix2983 = some suffix3000 := by decide +kernel

private theorem ok_root_4_1_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_5.r suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_4_1_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_5.v) T1_11 T2_3 T3_4 T4_1 T5_5 suffix1143 = some suffix3001 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_1 T5_5 suffix1144 = some suffix3001
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2960)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
            · exact ok_root_4_1_5_b0
            · exact ok_root_4_1_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_4_1_5_b2
            · exact ok_root_4_1_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1449)
            · exact ok_root_4_1_5_b4
            · exact ok_root_4_1_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1576)
            · exact ok_root_4_1_5_b6
            · exact ok_root_4_1_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1686)
            · exact ok_root_4_1_5_b8
            · exact ok_root_4_1_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2121)
            · exact ok_root_4_1_5_b10
            · exact ok_root_4_1_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_4_1_5_b12
            · exact ok_root_4_1_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
            · exact ok_root_4_1_5_b14
            · exact ok_root_4_1_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2961)
            · exact ok_root_4_1_5_b16
            · exact ok_root_4_1_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2962)
            · exact ok_root_4_1_5_b18
            · exact ok_root_4_1_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2963)
            · exact ok_root_4_1_5_b20
            · exact ok_root_4_1_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_4_1_5_b22
            · exact ok_root_4_1_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2966)
            · exact ok_root_4_1_5_b24
            · exact ok_root_4_1_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2974)
            · exact ok_root_4_1_5_b26
            · exact ok_root_4_1_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_4_1_5_b28
            · exact ok_root_4_1_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_4_1_5_b30
            · exact ok_root_4_1_5_b31

private theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix3001 = some suffix3007 := by decide +kernel

private theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix3007 = some suffix3008 := by decide +kernel

private theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix3008 = some suffix3009 := by decide +kernel

private theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_1_10 : run_root_4_1 T5_10 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_1_11 : run_root_4_1 T5_11 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix377 = some suffix3009 := by
  have h12 : allH [] run_root_4_1 suffix3009 = some suffix3009 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_2.v).add v.v) T1_11 T2_3 T3_4 T4_2 v

private theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix3009 = some suffix3009 := by decide +kernel

private theorem ok_root_4_2_4 : run_root_4_2 T5_4 suffix3009 = some suffix3075 := by decide +kernel

private theorem ok_root_4_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.l suffix3076 = some suffix3113 := by decide +kernel

private theorem ok_root_4_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.l T5_5.r suffix3113 = some suffix3115 := by decide +kernel

private theorem ok_root_4_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.l suffix3115 = some suffix3115 := by decide +kernel

private theorem ok_root_4_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_2.r T5_5.r suffix3115 = some suffix3115 := by decide +kernel

private theorem ok_root_4_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.l suffix3115 = some suffix3157 := by decide +kernel

private theorem ok_root_4_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.l T5_5.r suffix3157 = some suffix3160 := by decide +kernel

private theorem ok_root_4_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.l suffix3160 = some suffix3161 := by decide +kernel

private theorem ok_root_4_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_2.r T5_5.r suffix3161 = some suffix3161 := by decide +kernel

private theorem ok_root_4_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.l suffix3161 = some suffix3295 := by decide +kernel

private theorem ok_root_4_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.l T5_5.r suffix3295 = some suffix3348 := by decide +kernel

private theorem ok_root_4_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.l suffix3348 = some suffix3349 := by decide +kernel

private theorem ok_root_4_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_2.r T5_5.r suffix3349 = some suffix3350 := by decide +kernel

private theorem ok_root_4_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.l suffix3350 = some suffix3566 := by decide +kernel

private theorem ok_root_4_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.l T5_5.r suffix3566 = some suffix3663 := by decide +kernel

private theorem ok_root_4_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.l suffix3663 = some suffix3667 := by decide +kernel

private theorem ok_root_4_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.r T4_2.r T5_5.r suffix3667 = some suffix3670 := by decide +kernel

private theorem ok_root_4_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.l suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_4_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.l T5_5.r suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_4_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.l suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_4_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.l T4_2.r T5_5.r suffix3670 = some suffix3670 := by decide +kernel

private theorem ok_root_4_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.l suffix3670 = some suffix3671 := by decide +kernel

private theorem ok_root_4_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.l T5_5.r suffix3671 = some suffix3671 := by decide +kernel

private theorem ok_root_4_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.l suffix3671 = some suffix3671 := by decide +kernel

private theorem ok_root_4_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.l T3_4.r T4_2.r T5_5.r suffix3671 = some suffix3671 := by decide +kernel

private theorem ok_root_4_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.l suffix3671 = some suffix3672 := by decide +kernel

private theorem ok_root_4_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.l T5_5.r suffix3672 = some suffix3673 := by decide +kernel

private theorem ok_root_4_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.l suffix3673 = some suffix3673 := by decide +kernel

private theorem ok_root_4_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.l T4_2.r T5_5.r suffix3673 = some suffix3673 := by decide +kernel

private theorem ok_root_4_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.l suffix3673 = some suffix3674 := by decide +kernel

private theorem ok_root_4_2_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.l.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.l T5_5.r suffix3674 = some suffix3682 := by decide +kernel

private theorem ok_root_4_2_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.l.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.l suffix3682 = some suffix3682 := by decide +kernel

private theorem ok_root_4_2_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_2.r.v).add T5_5.r.v) T1_11.r T2_3.r T3_4.r T4_2.r T5_5.r suffix3682 = some suffix3683 := by decide +kernel

private theorem ok_root_4_2_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_2.v).add T5_5.v) T1_11 T2_3 T3_4 T4_2 T5_5 suffix3075 = some suffix3683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_2 T5_5 suffix3076 = some suffix3683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3113)
            · exact ok_root_4_2_5_b0
            · exact ok_root_4_2_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_4_2_5_b2
            · exact ok_root_4_2_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_4_2_5_b4
            · exact ok_root_4_2_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_4_2_5_b6
            · exact ok_root_4_2_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_4_2_5_b8
            · exact ok_root_4_2_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
            · exact ok_root_4_2_5_b10
            · exact ok_root_4_2_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3566)
            · exact ok_root_4_2_5_b12
            · exact ok_root_4_2_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_4_2_5_b14
            · exact ok_root_4_2_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_2_5_b16
            · exact ok_root_4_2_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_2_5_b18
            · exact ok_root_4_2_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_4_2_5_b20
            · exact ok_root_4_2_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
            · exact ok_root_4_2_5_b22
            · exact ok_root_4_2_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3672)
            · exact ok_root_4_2_5_b24
            · exact ok_root_4_2_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_4_2_5_b26
            · exact ok_root_4_2_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_4_2_5_b28
            · exact ok_root_4_2_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_4_2_5_b30
            · exact ok_root_4_2_5_b31

private theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix3683 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix3687 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix3687 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix3687 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2_10 : run_root_4_2 T5_10 suffix3687 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2_11 : run_root_4_2 T5_11 suffix3687 = some suffix3687 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix3009 = some suffix3687 := by
  have h12 : allH [] run_root_4_2 suffix3687 = some suffix3687 := rfl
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

private theorem ok_root_4_3 : run_root_4 T4_3 suffix3687 = some suffix3688 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix3688 = some suffix3688 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix3688 = some suffix3688 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix3688 = some suffix3688 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix3688 = some suffix3689 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix3689 = some suffix3690 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix3690 = some suffix3693 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix3693 = some suffix3696 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix3696 = some suffix3699 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix352 = some suffix3699 := by
  have h12 : allH [] run_root_4 suffix3699 = some suffix3699 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix3699 = some suffix3748 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix3748 = some suffix3755 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix3755 = some suffix3774 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix3774 = some suffix3838 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3838 = some suffix3976 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix3976 = some suffix4016 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix4016 = some suffix4031 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_3.v) T1_11 T2_3 L3 L4 L5 suffix0 = some suffix4031 := by
  have h12 : allH [] run_root suffix4031 = some suffix4031 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_3 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_03

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_3 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_3 L3 L4 L5 hs_11_3 = true := by
  rw [Replay11_03.original]
  exact Replay11_03.checked
#print axioms sub2_11_3
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_3 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
