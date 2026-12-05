import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_8.v).add v.v) T1_3 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add v.v) T1_3 T2_8 T3_2 v L5

private noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_8 T3_2 T4_0 v

private theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix14 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix17 = some suffix17 := by decide +kernel

private theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix17 = some suffix18 := by decide +kernel

private theorem ok_root_2_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.l suffix19 = some suffix19 := by decide +kernel

private theorem ok_root_2_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.r suffix19 = some suffix23 := by decide +kernel

private theorem ok_root_2_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.l suffix23 = some suffix23 := by decide +kernel

private theorem ok_root_2_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.r suffix23 = some suffix23 := by decide +kernel

private theorem ok_root_2_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.l suffix23 = some suffix29 := by decide +kernel

private theorem ok_root_2_0_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l suffix30 = some suffix31 := by decide +kernel

private theorem ok_root_2_0_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r suffix31 = some suffix62 := by decide +kernel

private theorem ok_root_2_0_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l suffix62 = some suffix62 := by decide +kernel

private theorem ok_root_2_0_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r suffix62 = some suffix63 := by decide +kernel

private theorem ok_root_2_0_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l suffix63 = some suffix96 := by decide +kernel

private theorem ok_root_2_0_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r suffix96 = some suffix129 := by decide +kernel

private theorem ok_root_2_0_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l suffix129 = some suffix130 := by decide +kernel

private theorem ok_root_2_0_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r suffix130 = some suffix131 := by decide +kernel

private theorem ok_root_2_0_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l suffix131 = some suffix132 := by decide +kernel

private theorem ok_root_2_0_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r suffix132 = some suffix133 := by decide +kernel

private theorem ok_root_2_0_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l suffix133 = some suffix133 := by decide +kernel

private theorem ok_root_2_0_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r suffix133 = some suffix134 := by decide +kernel

private theorem ok_root_2_0_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l suffix134 = some suffix157 := by decide +kernel

private theorem ok_root_2_0_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r suffix157 = some suffix190 := by decide +kernel

private theorem ok_root_2_0_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l suffix190 = some suffix191 := by decide +kernel

private theorem ok_root_2_0_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r suffix191 = some suffix192 := by decide +kernel

private theorem ok_root_2_0_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l suffix192 = some suffix193 := by decide +kernel

private theorem ok_root_2_0_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r suffix193 = some suffix194 := by decide +kernel

private theorem ok_root_2_0_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l suffix194 = some suffix194 := by decide +kernel

private theorem ok_root_2_0_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r suffix194 = some suffix195 := by decide +kernel

private theorem ok_root_2_0_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l suffix195 = some suffix218 := by decide +kernel

private theorem ok_root_2_0_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r suffix218 = some suffix251 := by decide +kernel

private theorem ok_root_2_0_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l suffix251 = some suffix252 := by decide +kernel

private theorem ok_root_2_0_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r suffix252 = some suffix253 := by decide +kernel

private theorem ok_root_2_0_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l suffix253 = some suffix254 := by decide +kernel

private theorem ok_root_2_0_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r suffix254 = some suffix255 := by decide +kernel

private theorem ok_root_2_0_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l suffix255 = some suffix255 := by decide +kernel

private theorem ok_root_2_0_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r suffix255 = some suffix256 := by decide +kernel

private theorem ok_root_2_0_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l suffix256 = some suffix276 := by decide +kernel

private theorem ok_root_2_0_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r suffix276 = some suffix309 := by decide +kernel

private theorem ok_root_2_0_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l suffix309 = some suffix310 := by decide +kernel

private theorem ok_root_2_0_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r suffix310 = some suffix311 := by decide +kernel

private theorem ok_root_2_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.r suffix29 = some suffix311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.r suffix30 = some suffix311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix62)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_0_10_b5_b0
            · exact ok_root_2_0_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix62)
            · exact ok_root_2_0_10_b5_b2
            · exact ok_root_2_0_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix96)
            · exact ok_root_2_0_10_b5_b4
            · exact ok_root_2_0_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix130)
            · exact ok_root_2_0_10_b5_b6
            · exact ok_root_2_0_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
            · exact ok_root_2_0_10_b5_b8
            · exact ok_root_2_0_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
            · exact ok_root_2_0_10_b5_b10
            · exact ok_root_2_0_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_0_10_b5_b12
            · exact ok_root_2_0_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix191)
            · exact ok_root_2_0_10_b5_b14
            · exact ok_root_2_0_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix193)
            · exact ok_root_2_0_10_b5_b16
            · exact ok_root_2_0_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
            · exact ok_root_2_0_10_b5_b18
            · exact ok_root_2_0_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_2_0_10_b5_b20
            · exact ok_root_2_0_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_10_b5_b22
            · exact ok_root_2_0_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_0_10_b5_b24
            · exact ok_root_2_0_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_2_0_10_b5_b26
            · exact ok_root_2_0_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_2_0_10_b5_b28
            · exact ok_root_2_0_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_2_0_10_b5_b30
            · exact ok_root_2_0_10_b5_b31

private theorem ok_root_2_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.l suffix311 = some suffix311 := by decide +kernel

private theorem ok_root_2_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.r suffix311 = some suffix314 := by decide +kernel

private theorem ok_root_2_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.l suffix314 = some suffix314 := by decide +kernel

private theorem ok_root_2_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.r suffix314 = some suffix314 := by decide +kernel

private theorem ok_root_2_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.l suffix314 = some suffix314 := by decide +kernel

private theorem ok_root_2_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.r suffix314 = some suffix314 := by decide +kernel

private theorem ok_root_2_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.l suffix314 = some suffix315 := by decide +kernel

private theorem ok_root_2_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.r suffix315 = some suffix324 := by decide +kernel

private theorem ok_root_2_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.l suffix324 = some suffix324 := by decide +kernel

private theorem ok_root_2_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.r suffix324 = some suffix324 := by decide +kernel

private theorem ok_root_2_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.l suffix324 = some suffix324 := by decide +kernel

private theorem ok_root_2_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.r suffix324 = some suffix325 := by decide +kernel

private theorem ok_root_2_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.l suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_2_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.r suffix325 = some suffix325 := by decide +kernel

private theorem ok_root_2_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.l suffix325 = some suffix326 := by decide +kernel

private theorem ok_root_2_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.r suffix326 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.l suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.r suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.l suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.r suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.l suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.r suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.l suffix336 = some suffix336 := by decide +kernel

private theorem ok_root_2_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.r suffix336 = some suffix341 := by decide +kernel

private theorem ok_root_2_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.l suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_2_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.r suffix341 = some suffix341 := by decide +kernel

private theorem ok_root_2_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_0.v).add T5_10.v) T1_3 T2_8 T3_2 T4_0 T5_10 suffix18 = some suffix341 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_2 T4_0 T5_10 suffix19 = some suffix341
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix19)
            · exact ok_root_2_0_10_b0
            · exact ok_root_2_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
            · exact ok_root_2_0_10_b2
            · exact ok_root_2_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix29)
            · exact ok_root_2_0_10_b4
            · exact ok_root_2_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
            · exact ok_root_2_0_10_b6
            · exact ok_root_2_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_0_10_b8
            · exact ok_root_2_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_0_10_b10
            · exact ok_root_2_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
            · exact ok_root_2_0_10_b12
            · exact ok_root_2_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_0_10_b14
            · exact ok_root_2_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_0_10_b16
            · exact ok_root_2_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
            · exact ok_root_2_0_10_b18
            · exact ok_root_2_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
            · exact ok_root_2_0_10_b20
            · exact ok_root_2_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b22
            · exact ok_root_2_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b24
            · exact ok_root_2_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b26
            · exact ok_root_2_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b28
            · exact ok_root_2_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
            · exact ok_root_2_0_10_b30
            · exact ok_root_2_0_10_b31

private theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.l suffix342 = some suffix347 := by decide +kernel

private theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.r suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.l suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.r suffix348 = some suffix348 := by decide +kernel

private theorem ok_root_2_0_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix349 = some suffix382 := by decide +kernel

private theorem ok_root_2_0_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix382 = some suffix383 := by decide +kernel

private theorem ok_root_2_0_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix383 = some suffix384 := by decide +kernel

private theorem ok_root_2_0_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix384 = some suffix385 := by decide +kernel

private theorem ok_root_2_0_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix385 = some suffix418 := by decide +kernel

private theorem ok_root_2_0_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix418 = some suffix451 := by decide +kernel

private theorem ok_root_2_0_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix451 = some suffix484 := by decide +kernel

private theorem ok_root_2_0_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix484 = some suffix517 := by decide +kernel

private theorem ok_root_2_0_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix517 = some suffix518 := by decide +kernel

private theorem ok_root_2_0_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix518 = some suffix519 := by decide +kernel

private theorem ok_root_2_0_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix519 = some suffix520 := by decide +kernel

private theorem ok_root_2_0_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix520 = some suffix521 := by decide +kernel

private theorem ok_root_2_0_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix521 = some suffix554 := by decide +kernel

private theorem ok_root_2_0_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix554 = some suffix555 := by decide +kernel

private theorem ok_root_2_0_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix555 = some suffix556 := by decide +kernel

private theorem ok_root_2_0_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix556 = some suffix557 := by decide +kernel

private theorem ok_root_2_0_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix557 = some suffix558 := by decide +kernel

private theorem ok_root_2_0_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix558 = some suffix559 := by decide +kernel

private theorem ok_root_2_0_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix559 = some suffix560 := by decide +kernel

private theorem ok_root_2_0_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix560 = some suffix561 := by decide +kernel

private theorem ok_root_2_0_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix561 = some suffix594 := by decide +kernel

private theorem ok_root_2_0_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_2_0_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_2_0_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix596 = some suffix597 := by decide +kernel

private theorem ok_root_2_0_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix597 = some suffix598 := by decide +kernel

private theorem ok_root_2_0_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix598 = some suffix599 := by decide +kernel

private theorem ok_root_2_0_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix599 = some suffix600 := by decide +kernel

private theorem ok_root_2_0_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix600 = some suffix601 := by decide +kernel

private theorem ok_root_2_0_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix601 = some suffix602 := by decide +kernel

private theorem ok_root_2_0_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix602 = some suffix603 := by decide +kernel

private theorem ok_root_2_0_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix603 = some suffix604 := by decide +kernel

private theorem ok_root_2_0_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix604 = some suffix605 := by decide +kernel

private theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_11.l suffix348 = some suffix605 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_0.l T5_11.l suffix349 = some suffix605
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix517)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_2_0_11_b4_b0
            · exact ok_root_2_0_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_2_0_11_b4_b2
            · exact ok_root_2_0_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_2_0_11_b4_b4
            · exact ok_root_2_0_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix484)
            · exact ok_root_2_0_11_b4_b6
            · exact ok_root_2_0_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
            · exact ok_root_2_0_11_b4_b8
            · exact ok_root_2_0_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_2_0_11_b4_b10
            · exact ok_root_2_0_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
            · exact ok_root_2_0_11_b4_b12
            · exact ok_root_2_0_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
            · exact ok_root_2_0_11_b4_b14
            · exact ok_root_2_0_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
            · exact ok_root_2_0_11_b4_b16
            · exact ok_root_2_0_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
            · exact ok_root_2_0_11_b4_b18
            · exact ok_root_2_0_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_2_0_11_b4_b20
            · exact ok_root_2_0_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_2_0_11_b4_b22
            · exact ok_root_2_0_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
            · exact ok_root_2_0_11_b4_b24
            · exact ok_root_2_0_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
            · exact ok_root_2_0_11_b4_b26
            · exact ok_root_2_0_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_2_0_11_b4_b28
            · exact ok_root_2_0_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_2_0_11_b4_b30
            · exact ok_root_2_0_11_b4_b31

private theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_11.r suffix605 = some suffix619 := by decide +kernel

private theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_11.l suffix619 = some suffix630 := by decide +kernel

private theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_11.r suffix630 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_11.l suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_11.r suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_11.l suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_11.r suffix631 = some suffix631 := by decide +kernel

private theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_11.l suffix631 = some suffix642 := by decide +kernel

private theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_11.r suffix642 = some suffix643 := by decide +kernel

private theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_11.l suffix643 = some suffix644 := by decide +kernel

private theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_11.r suffix644 = some suffix645 := by decide +kernel

private theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_11.l suffix645 = some suffix646 := by decide +kernel

private theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_11.r suffix646 = some suffix646 := by decide +kernel

private theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_11.l suffix646 = some suffix646 := by decide +kernel

private theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_11.r suffix646 = some suffix646 := by decide +kernel

private theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_11.l suffix646 = some suffix660 := by decide +kernel

private theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_11.r suffix660 = some suffix661 := by decide +kernel

private theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_11.l suffix661 = some suffix662 := by decide +kernel

private theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_11.r suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_11.l suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_11.r suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_11.l suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_11.r suffix663 = some suffix663 := by decide +kernel

private theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_11.l suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_11.r suffix664 = some suffix665 := by decide +kernel

private theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_11.l suffix665 = some suffix666 := by decide +kernel

private theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_11.r suffix666 = some suffix667 := by decide +kernel

private theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_3 T2_8 T3_2 T4_0 T5_11 suffix341 = some suffix667 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_2 T4_0 T5_11 suffix342 = some suffix667
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix645)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

private theorem ok_root_2_0 : run_root_2 T4_0 suffix14 = some suffix667 := by
  have h12 : allH [] run_root_2_0 suffix667 = some suffix667 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

private theorem ok_root_2_1 : run_root_2 T4_1 suffix667 = some suffix670 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix670 = some suffix670 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix670 = some suffix683 := by decide +kernel

private noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_11.v).add v.v) T1_3 T2_8 T3_2 T4_11 v

private theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix683 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_6 : run_root_2_11 T5_6 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_7 : run_root_2_11 T5_7 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_8 : run_root_2_11 T5_8 suffix684 = some suffix684 := by decide +kernel

private theorem ok_root_2_11_9 : run_root_2_11 T5_9 suffix684 = some suffix690 := by decide +kernel

private theorem ok_root_2_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_11.l T5_10.l suffix691 = some suffix712 := by decide +kernel

private theorem ok_root_2_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_11.l T5_10.r suffix712 = some suffix785 := by decide +kernel

private theorem ok_root_2_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_11.r T5_10.l suffix785 = some suffix790 := by decide +kernel

private theorem ok_root_2_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_11.r T5_10.r suffix790 = some suffix859 := by decide +kernel

private theorem ok_root_2_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_11.l T5_10.l suffix859 = some suffix970 := by decide +kernel

private theorem ok_root_2_11_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.l.l T5_10.r.l suffix971 = some suffix982 := by decide +kernel

private theorem ok_root_2_11_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.l.l T5_10.r.r suffix982 = some suffix983 := by decide +kernel

private theorem ok_root_2_11_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.l.r T5_10.r.l suffix983 = some suffix1016 := by decide +kernel

private theorem ok_root_2_11_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.l.r T5_10.r.r suffix1016 = some suffix1047 := by decide +kernel

private theorem ok_root_2_11_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.l.l T5_10.r.l suffix1047 = some suffix1048 := by decide +kernel

private theorem ok_root_2_11_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.l.l T5_10.r.r suffix1048 = some suffix1049 := by decide +kernel

private theorem ok_root_2_11_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.l.r T5_10.r.l suffix1049 = some suffix1082 := by decide +kernel

private theorem ok_root_2_11_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.l.r T5_10.r.r suffix1082 = some suffix1115 := by decide +kernel

private theorem ok_root_2_11_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.l.l T5_10.r.l suffix1115 = some suffix1116 := by decide +kernel

private theorem ok_root_2_11_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.l.l T5_10.r.r suffix1116 = some suffix1116 := by decide +kernel

private theorem ok_root_2_11_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.l.r T5_10.r.l suffix1116 = some suffix1128 := by decide +kernel

private theorem ok_root_2_11_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.l.r T5_10.r.r suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_2_11_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.l.l T5_10.r.l suffix1129 = some suffix1130 := by decide +kernel

private theorem ok_root_2_11_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.l.l T5_10.r.r suffix1130 = some suffix1131 := by decide +kernel

private theorem ok_root_2_11_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.l.r T5_10.r.l suffix1131 = some suffix1151 := by decide +kernel

private theorem ok_root_2_11_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.l.r T5_10.r.r suffix1151 = some suffix1170 := by decide +kernel

private theorem ok_root_2_11_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.l.l T5_10.r.l suffix1170 = some suffix1171 := by decide +kernel

private theorem ok_root_2_11_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.l.l T5_10.r.r suffix1171 = some suffix1172 := by decide +kernel

private theorem ok_root_2_11_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.l.r T5_10.r.l suffix1172 = some suffix1202 := by decide +kernel

private theorem ok_root_2_11_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.l.r T5_10.r.r suffix1202 = some suffix1224 := by decide +kernel

private theorem ok_root_2_11_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.l.l T5_10.r.l suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_2_11_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.l.l T5_10.r.r suffix1225 = some suffix1226 := by decide +kernel

private theorem ok_root_2_11_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.l.r T5_10.r.l suffix1226 = some suffix1253 := by decide +kernel

private theorem ok_root_2_11_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.l.r T5_10.r.r suffix1253 = some suffix1276 := by decide +kernel

private theorem ok_root_2_11_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.l.l T5_10.r.l suffix1276 = some suffix1277 := by decide +kernel

private theorem ok_root_2_11_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.l.l T5_10.r.r suffix1277 = some suffix1277 := by decide +kernel

private theorem ok_root_2_11_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.l.r T5_10.r.l suffix1277 = some suffix1286 := by decide +kernel

private theorem ok_root_2_11_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.l.r T5_10.r.r suffix1286 = some suffix1287 := by decide +kernel

private theorem ok_root_2_11_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.l.l T5_10.r.l suffix1287 = some suffix1288 := by decide +kernel

private theorem ok_root_2_11_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.l.l T5_10.r.r suffix1288 = some suffix1288 := by decide +kernel

private theorem ok_root_2_11_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.l.r T5_10.r.l suffix1288 = some suffix1307 := by decide +kernel

private theorem ok_root_2_11_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.l.r T5_10.r.r suffix1307 = some suffix1321 := by decide +kernel

private theorem ok_root_2_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_11.l T5_10.r suffix970 = some suffix1321 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_11.l T5_10.r suffix971 = some suffix1321
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix982)
            · exact ok_root_2_11_10_b5_b0
            · exact ok_root_2_11_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
            · exact ok_root_2_11_10_b5_b2
            · exact ok_root_2_11_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_2_11_10_b5_b4
            · exact ok_root_2_11_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_2_11_10_b5_b6
            · exact ok_root_2_11_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_2_11_10_b5_b8
            · exact ok_root_2_11_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_2_11_10_b5_b10
            · exact ok_root_2_11_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_2_11_10_b5_b12
            · exact ok_root_2_11_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1151)
            · exact ok_root_2_11_10_b5_b14
            · exact ok_root_2_11_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
            · exact ok_root_2_11_10_b5_b16
            · exact ok_root_2_11_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_2_11_10_b5_b18
            · exact ok_root_2_11_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_11_10_b5_b20
            · exact ok_root_2_11_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1253)
            · exact ok_root_2_11_10_b5_b22
            · exact ok_root_2_11_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
            · exact ok_root_2_11_10_b5_b24
            · exact ok_root_2_11_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_2_11_10_b5_b26
            · exact ok_root_2_11_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_2_11_10_b5_b28
            · exact ok_root_2_11_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
            · exact ok_root_2_11_10_b5_b30
            · exact ok_root_2_11_10_b5_b31

private theorem ok_root_2_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_11.r T5_10.l suffix1321 = some suffix1530 := by decide +kernel

private theorem ok_root_2_11_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix1531 = some suffix1564 := by decide +kernel

private theorem ok_root_2_11_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix1564 = some suffix1597 := by decide +kernel

private theorem ok_root_2_11_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix1597 = some suffix1628 := by decide +kernel

private theorem ok_root_2_11_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix1628 = some suffix1661 := by decide +kernel

private theorem ok_root_2_11_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix1661 = some suffix1694 := by decide +kernel

private theorem ok_root_2_11_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix1694 = some suffix1727 := by decide +kernel

private theorem ok_root_2_11_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix1727 = some suffix1760 := by decide +kernel

private theorem ok_root_2_11_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix1760 = some suffix1793 := by decide +kernel

private theorem ok_root_2_11_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix1793 = some suffix1816 := by decide +kernel

private theorem ok_root_2_11_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix1816 = some suffix1817 := by decide +kernel

private theorem ok_root_2_11_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix1817 = some suffix1818 := by decide +kernel

private theorem ok_root_2_11_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix1818 = some suffix1819 := by decide +kernel

private theorem ok_root_2_11_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix1819 = some suffix1852 := by decide +kernel

private theorem ok_root_2_11_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix1852 = some suffix1885 := by decide +kernel

private theorem ok_root_2_11_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix1885 = some suffix1918 := by decide +kernel

private theorem ok_root_2_11_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix1918 = some suffix1951 := by decide +kernel

private theorem ok_root_2_11_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.l suffix1951 = some suffix1982 := by decide +kernel

private theorem ok_root_2_11_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.l T5_10.r.r suffix1982 = some suffix2015 := by decide +kernel

private theorem ok_root_2_11_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.l suffix2015 = some suffix2036 := by decide +kernel

private theorem ok_root_2_11_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.r T5_10.r.r suffix2036 = some suffix2069 := by decide +kernel

private theorem ok_root_2_11_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.l suffix2069 = some suffix2102 := by decide +kernel

private theorem ok_root_2_11_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.l T5_10.r.r suffix2102 = some suffix2135 := by decide +kernel

private theorem ok_root_2_11_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.l suffix2135 = some suffix2168 := by decide +kernel

private theorem ok_root_2_11_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.r T5_10.r.r suffix2168 = some suffix2201 := by decide +kernel

private theorem ok_root_2_11_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.l suffix2201 = some suffix2222 := by decide +kernel

private theorem ok_root_2_11_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.l T5_10.r.r suffix2222 = some suffix2245 := by decide +kernel

private theorem ok_root_2_11_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.l suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_2_11_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.r T5_10.r.r suffix2246 = some suffix2247 := by decide +kernel

private theorem ok_root_2_11_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.l suffix2247 = some suffix2280 := by decide +kernel

private theorem ok_root_2_11_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.l T5_10.r.r suffix2280 = some suffix2313 := by decide +kernel

private theorem ok_root_2_11_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.l suffix2313 = some suffix2345 := by decide +kernel

private theorem ok_root_2_11_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.r T5_10.r.r suffix2345 = some suffix2378 := by decide +kernel

private theorem ok_root_2_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_11.r T5_10.r suffix1530 = some suffix2378 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_11.r T5_10.r suffix1531 = some suffix2378
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
            · exact ok_root_2_11_10_b7_b0
            · exact ok_root_2_11_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_2_11_10_b7_b2
            · exact ok_root_2_11_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
            · exact ok_root_2_11_10_b7_b4
            · exact ok_root_2_11_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_2_11_10_b7_b6
            · exact ok_root_2_11_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
            · exact ok_root_2_11_10_b7_b8
            · exact ok_root_2_11_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1818)
            · exact ok_root_2_11_10_b7_b10
            · exact ok_root_2_11_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1852)
            · exact ok_root_2_11_10_b7_b12
            · exact ok_root_2_11_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
            · exact ok_root_2_11_10_b7_b14
            · exact ok_root_2_11_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2201)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1982)
            · exact ok_root_2_11_10_b7_b16
            · exact ok_root_2_11_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2036)
            · exact ok_root_2_11_10_b7_b18
            · exact ok_root_2_11_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2102)
            · exact ok_root_2_11_10_b7_b20
            · exact ok_root_2_11_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2168)
            · exact ok_root_2_11_10_b7_b22
            · exact ok_root_2_11_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
            · exact ok_root_2_11_10_b7_b24
            · exact ok_root_2_11_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
            · exact ok_root_2_11_10_b7_b26
            · exact ok_root_2_11_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
            · exact ok_root_2_11_10_b7_b28
            · exact ok_root_2_11_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
            · exact ok_root_2_11_10_b7_b30
            · exact ok_root_2_11_10_b7_b31

private theorem ok_root_2_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_11.l T5_10.l suffix2378 = some suffix2379 := by decide +kernel

private theorem ok_root_2_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_11.l T5_10.r suffix2379 = some suffix2380 := by decide +kernel

private theorem ok_root_2_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_11.r T5_10.l suffix2380 = some suffix2380 := by decide +kernel

private theorem ok_root_2_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_11.r T5_10.r suffix2380 = some suffix2381 := by decide +kernel

private theorem ok_root_2_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_11.l T5_10.l suffix2381 = some suffix2382 := by decide +kernel

private theorem ok_root_2_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_11.l T5_10.r suffix2382 = some suffix2388 := by decide +kernel

private theorem ok_root_2_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_11.r T5_10.l suffix2388 = some suffix2393 := by decide +kernel

private theorem ok_root_2_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_11.r T5_10.r suffix2393 = some suffix2411 := by decide +kernel

private theorem ok_root_2_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_11.l T5_10.l suffix2411 = some suffix2412 := by decide +kernel

private theorem ok_root_2_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_11.l T5_10.r suffix2412 = some suffix2415 := by decide +kernel

private theorem ok_root_2_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_11.r T5_10.l suffix2415 = some suffix2416 := by decide +kernel

private theorem ok_root_2_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_11.r T5_10.r suffix2416 = some suffix2420 := by decide +kernel

private theorem ok_root_2_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_11.l T5_10.l suffix2420 = some suffix2421 := by decide +kernel

private theorem ok_root_2_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_11.l T5_10.r suffix2421 = some suffix2430 := by decide +kernel

private theorem ok_root_2_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_11.r T5_10.l suffix2430 = some suffix2437 := by decide +kernel

private theorem ok_root_2_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_11.r T5_10.r suffix2437 = some suffix2459 := by decide +kernel

private theorem ok_root_2_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_11.l T5_10.l suffix2459 = some suffix2460 := by decide +kernel

private theorem ok_root_2_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_11.l T5_10.r suffix2460 = some suffix2461 := by decide +kernel

private theorem ok_root_2_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_11.r T5_10.l suffix2461 = some suffix2461 := by decide +kernel

private theorem ok_root_2_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_11.r T5_10.r suffix2461 = some suffix2462 := by decide +kernel

private theorem ok_root_2_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_11.l T5_10.l suffix2462 = some suffix2463 := by decide +kernel

private theorem ok_root_2_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_11.l T5_10.r suffix2463 = some suffix2464 := by decide +kernel

private theorem ok_root_2_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_11.r T5_10.l suffix2464 = some suffix2466 := by decide +kernel

private theorem ok_root_2_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_11.r T5_10.r suffix2466 = some suffix2477 := by decide +kernel

private theorem ok_root_2_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_11.v).add T5_10.v) T1_3 T2_8 T3_2 T4_11 T5_10 suffix690 = some suffix2477 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_2 T4_11 T5_10 suffix691 = some suffix2477
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_2_11_10_b0
            · exact ok_root_2_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_11_10_b2
            · exact ok_root_2_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_2_11_10_b4
            · exact ok_root_2_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_2_11_10_b6
            · exact ok_root_2_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2379)
            · exact ok_root_2_11_10_b8
            · exact ok_root_2_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
            · exact ok_root_2_11_10_b10
            · exact ok_root_2_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_2_11_10_b12
            · exact ok_root_2_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_2_11_10_b14
            · exact ok_root_2_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2420)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2412)
            · exact ok_root_2_11_10_b16
            · exact ok_root_2_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2416)
            · exact ok_root_2_11_10_b18
            · exact ok_root_2_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
            · exact ok_root_2_11_10_b20
            · exact ok_root_2_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
            · exact ok_root_2_11_10_b22
            · exact ok_root_2_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_11_10_b24
            · exact ok_root_2_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
            · exact ok_root_2_11_10_b26
            · exact ok_root_2_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
            · exact ok_root_2_11_10_b28
            · exact ok_root_2_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
            · exact ok_root_2_11_10_b30
            · exact ok_root_2_11_10_b31

private theorem ok_root_2_11_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_11.l T5_11.l suffix2478 = some suffix2481 := by decide +kernel

private theorem ok_root_2_11_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_11.l T5_11.r suffix2481 = some suffix2481 := by decide +kernel

private theorem ok_root_2_11_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_11.r T5_11.l suffix2481 = some suffix2492 := by decide +kernel

private theorem ok_root_2_11_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_11.r T5_11.r suffix2492 = some suffix2493 := by decide +kernel

private theorem ok_root_2_11_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.r T4_11.l T5_11.l suffix2493 = some suffix2503 := by decide +kernel

private theorem ok_root_2_11_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.r T4_11.l T5_11.r suffix2503 = some suffix2503 := by decide +kernel

private theorem ok_root_2_11_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.l T5_11.l.l suffix2504 = some suffix2536 := by decide +kernel

private theorem ok_root_2_11_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.l T5_11.l.r suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_2_11_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.r T5_11.l.l suffix2537 = some suffix2570 := by decide +kernel

private theorem ok_root_2_11_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_11.r.r T5_11.l.r suffix2570 = some suffix2571 := by decide +kernel

private theorem ok_root_2_11_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.l T5_11.l.l suffix2571 = some suffix2604 := by decide +kernel

private theorem ok_root_2_11_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.l T5_11.l.r suffix2604 = some suffix2605 := by decide +kernel

private theorem ok_root_2_11_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.r T5_11.l.l suffix2605 = some suffix2638 := by decide +kernel

private theorem ok_root_2_11_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_11.r.r T5_11.l.r suffix2638 = some suffix2639 := by decide +kernel

private theorem ok_root_2_11_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.l T5_11.l.l suffix2639 = some suffix2640 := by decide +kernel

private theorem ok_root_2_11_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.l T5_11.l.r suffix2640 = some suffix2641 := by decide +kernel

private theorem ok_root_2_11_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.r T5_11.l.l suffix2641 = some suffix2642 := by decide +kernel

private theorem ok_root_2_11_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_11.r.r T5_11.l.r suffix2642 = some suffix2643 := by decide +kernel

private theorem ok_root_2_11_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.l T5_11.l.l suffix2643 = some suffix2672 := by decide +kernel

private theorem ok_root_2_11_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.l T5_11.l.r suffix2672 = some suffix2673 := by decide +kernel

private theorem ok_root_2_11_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.r T5_11.l.l suffix2673 = some suffix2706 := by decide +kernel

private theorem ok_root_2_11_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_11.r.r T5_11.l.r suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_2_11_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.l T5_11.l.l suffix2707 = some suffix2708 := by decide +kernel

private theorem ok_root_2_11_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.l T5_11.l.r suffix2708 = some suffix2709 := by decide +kernel

private theorem ok_root_2_11_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.r T5_11.l.l suffix2709 = some suffix2710 := by decide +kernel

private theorem ok_root_2_11_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_11.r.r T5_11.l.r suffix2710 = some suffix2711 := by decide +kernel

private theorem ok_root_2_11_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.l T5_11.l.l suffix2711 = some suffix2743 := by decide +kernel

private theorem ok_root_2_11_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.l T5_11.l.r suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_2_11_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.r T5_11.l.l suffix2744 = some suffix2777 := by decide +kernel

private theorem ok_root_2_11_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_11.r.r T5_11.l.r suffix2777 = some suffix2778 := by decide +kernel

private theorem ok_root_2_11_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.l T5_11.l.l suffix2778 = some suffix2779 := by decide +kernel

private theorem ok_root_2_11_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.l T5_11.l.r suffix2779 = some suffix2780 := by decide +kernel

private theorem ok_root_2_11_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.r T5_11.l.l suffix2780 = some suffix2781 := by decide +kernel

private theorem ok_root_2_11_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_11.r.r T5_11.l.r suffix2781 = some suffix2782 := by decide +kernel

private theorem ok_root_2_11_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.l T5_11.l.l suffix2782 = some suffix2807 := by decide +kernel

private theorem ok_root_2_11_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.l T5_11.l.r suffix2807 = some suffix2808 := by decide +kernel

private theorem ok_root_2_11_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.r T5_11.l.l suffix2808 = some suffix2841 := by decide +kernel

private theorem ok_root_2_11_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_11.r.r T5_11.l.r suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_2_11_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.r T4_11.r T5_11.l suffix2503 = some suffix2842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_11.r T5_11.l suffix2504 = some suffix2842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2536)
            · exact ok_root_2_11_11_b6_b0
            · exact ok_root_2_11_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2570)
            · exact ok_root_2_11_11_b6_b2
            · exact ok_root_2_11_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_2_11_11_b6_b4
            · exact ok_root_2_11_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
            · exact ok_root_2_11_11_b6_b6
            · exact ok_root_2_11_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_2_11_11_b6_b8
            · exact ok_root_2_11_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_2_11_11_b6_b10
            · exact ok_root_2_11_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
            · exact ok_root_2_11_11_b6_b12
            · exact ok_root_2_11_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
            · exact ok_root_2_11_11_b6_b14
            · exact ok_root_2_11_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2778)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_2_11_11_b6_b16
            · exact ok_root_2_11_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_2_11_11_b6_b18
            · exact ok_root_2_11_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_2_11_11_b6_b20
            · exact ok_root_2_11_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2777)
            · exact ok_root_2_11_11_b6_b22
            · exact ok_root_2_11_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2779)
            · exact ok_root_2_11_11_b6_b24
            · exact ok_root_2_11_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
            · exact ok_root_2_11_11_b6_b26
            · exact ok_root_2_11_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2807)
            · exact ok_root_2_11_11_b6_b28
            · exact ok_root_2_11_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_2_11_11_b6_b30
            · exact ok_root_2_11_11_b6_b31

private theorem ok_root_2_11_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.r T4_11.r T5_11.r suffix2842 = some suffix2843 := by decide +kernel

private theorem ok_root_2_11_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.l T4_11.l T5_11.l suffix2843 = some suffix2843 := by decide +kernel

private theorem ok_root_2_11_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.l T4_11.l T5_11.r suffix2843 = some suffix2843 := by decide +kernel

private theorem ok_root_2_11_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.l T4_11.r T5_11.l suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_2_11_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.l T4_11.r T5_11.r suffix2844 = some suffix2844 := by decide +kernel

private theorem ok_root_2_11_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.r T4_11.l T5_11.l suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_2_11_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.r T4_11.l T5_11.r suffix2845 = some suffix2845 := by decide +kernel

private theorem ok_root_2_11_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_2.r T4_11.r T5_11.l suffix2845 = some suffix2855 := by decide +kernel

private theorem ok_root_2_11_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_2.r T4_11.r T5_11.r suffix2855 = some suffix2855 := by decide +kernel

private theorem ok_root_2_11_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.l T4_11.l T5_11.l suffix2855 = some suffix2856 := by decide +kernel

private theorem ok_root_2_11_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.l T4_11.l T5_11.r suffix2856 = some suffix2856 := by decide +kernel

private theorem ok_root_2_11_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.l T4_11.r T5_11.l suffix2856 = some suffix2857 := by decide +kernel

private theorem ok_root_2_11_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.l T4_11.r T5_11.r suffix2857 = some suffix2857 := by decide +kernel

private theorem ok_root_2_11_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.r T4_11.l T5_11.l suffix2857 = some suffix2858 := by decide +kernel

private theorem ok_root_2_11_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.r T4_11.l T5_11.r suffix2858 = some suffix2858 := by decide +kernel

private theorem ok_root_2_11_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_2.r T4_11.r T5_11.l suffix2858 = some suffix2873 := by decide +kernel

private theorem ok_root_2_11_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_2.r T4_11.r T5_11.r suffix2873 = some suffix2874 := by decide +kernel

private theorem ok_root_2_11_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.l T4_11.l T5_11.l suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_11_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.l T4_11.l T5_11.r suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_11_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.l T4_11.r T5_11.l suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_11_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.l T4_11.r T5_11.r suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_11_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.r T4_11.l T5_11.l suffix2874 = some suffix2875 := by decide +kernel

private theorem ok_root_2_11_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.r T4_11.l T5_11.r suffix2875 = some suffix2875 := by decide +kernel

private theorem ok_root_2_11_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_2.r T4_11.r T5_11.l suffix2875 = some suffix2876 := by decide +kernel

private theorem ok_root_2_11_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_2.r T4_11.r T5_11.r suffix2876 = some suffix2876 := by decide +kernel

private theorem ok_root_2_11_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_11.v).add T5_11.v) T1_3 T2_8 T3_2 T4_11 T5_11 suffix2477 = some suffix2876 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_2 T4_11 T5_11 suffix2478 = some suffix2876
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2481)
            · exact ok_root_2_11_11_b0
            · exact ok_root_2_11_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_2_11_11_b2
            · exact ok_root_2_11_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_2_11_11_b4
            · exact ok_root_2_11_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_2_11_11_b6
            · exact ok_root_2_11_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_2_11_11_b8
            · exact ok_root_2_11_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_2_11_11_b10
            · exact ok_root_2_11_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_2_11_11_b12
            · exact ok_root_2_11_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2855)
            · exact ok_root_2_11_11_b14
            · exact ok_root_2_11_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_2_11_11_b16
            · exact ok_root_2_11_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2857)
            · exact ok_root_2_11_11_b18
            · exact ok_root_2_11_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2858)
            · exact ok_root_2_11_11_b20
            · exact ok_root_2_11_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
            · exact ok_root_2_11_11_b22
            · exact ok_root_2_11_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_2_11_11_b24
            · exact ok_root_2_11_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_2_11_11_b26
            · exact ok_root_2_11_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_2_11_11_b28
            · exact ok_root_2_11_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
            · exact ok_root_2_11_11_b30
            · exact ok_root_2_11_11_b31

private theorem ok_root_2_11 : run_root_2 T4_11 suffix683 = some suffix2876 := by
  have h12 : allH [] run_root_2_11 suffix2876 = some suffix2876 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

private theorem ok_root_2 : run_root T3_2 suffix14 = some suffix2876 := by
  have h12 : allH [] run_root_2 suffix2876 = some suffix2876 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add v.v) T1_3 T2_8 T3_3 v L5

private noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_0.v).add v.v) T1_3 T2_8 T3_3 T4_0 v

private theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix2876 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix2886 = some suffix2886 := by decide +kernel

private theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix2886 = some suffix2887 := by decide +kernel

private theorem ok_root_3_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.l T4_0.l T5_10.l suffix2888 = some suffix2901 := by decide +kernel

private theorem ok_root_3_0_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix2902 = some suffix2935 := by decide +kernel

private theorem ok_root_3_0_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix2935 = some suffix2968 := by decide +kernel

private theorem ok_root_3_0_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix2968 = some suffix2969 := by decide +kernel

private theorem ok_root_3_0_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix2969 = some suffix3002 := by decide +kernel

private theorem ok_root_3_0_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix3002 = some suffix3035 := by decide +kernel

private theorem ok_root_3_0_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix3035 = some suffix3068 := by decide +kernel

private theorem ok_root_3_0_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix3068 = some suffix3069 := by decide +kernel

private theorem ok_root_3_0_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix3069 = some suffix3102 := by decide +kernel

private theorem ok_root_3_0_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix3102 = some suffix3135 := by decide +kernel

private theorem ok_root_3_0_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix3135 = some suffix3168 := by decide +kernel

private theorem ok_root_3_0_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix3168 = some suffix3169 := by decide +kernel

private theorem ok_root_3_0_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix3169 = some suffix3202 := by decide +kernel

private theorem ok_root_3_0_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix3202 = some suffix3235 := by decide +kernel

private theorem ok_root_3_0_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix3235 = some suffix3268 := by decide +kernel

private theorem ok_root_3_0_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix3268 = some suffix3293 := by decide +kernel

private theorem ok_root_3_0_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix3293 = some suffix3326 := by decide +kernel

private theorem ok_root_3_0_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix3326 = some suffix3357 := by decide +kernel

private theorem ok_root_3_0_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix3357 = some suffix3390 := by decide +kernel

private theorem ok_root_3_0_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix3390 = some suffix3391 := by decide +kernel

private theorem ok_root_3_0_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix3391 = some suffix3423 := by decide +kernel

private theorem ok_root_3_0_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix3423 = some suffix3440 := by decide +kernel

private theorem ok_root_3_0_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix3440 = some suffix3471 := by decide +kernel

private theorem ok_root_3_0_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix3471 = some suffix3472 := by decide +kernel

private theorem ok_root_3_0_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix3472 = some suffix3504 := by decide +kernel

private theorem ok_root_3_0_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix3504 = some suffix3536 := by decide +kernel

private theorem ok_root_3_0_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix3536 = some suffix3569 := by decide +kernel

private theorem ok_root_3_0_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix3569 = some suffix3570 := by decide +kernel

private theorem ok_root_3_0_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix3570 = some suffix3602 := by decide +kernel

private theorem ok_root_3_0_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix3602 = some suffix3633 := by decide +kernel

private theorem ok_root_3_0_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix3633 = some suffix3666 := by decide +kernel

private theorem ok_root_3_0_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix3666 = some suffix3667 := by decide +kernel

private theorem ok_root_3_0_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix3667 = some suffix3700 := by decide +kernel

private theorem ok_root_3_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.l T4_0.l T5_10.r suffix2901 = some suffix3700 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_0.l T5_10.r suffix2902 = some suffix3700
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_3_0_10_b1_b0
            · exact ok_root_3_0_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
            · exact ok_root_3_0_10_b1_b2
            · exact ok_root_3_0_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_3_0_10_b1_b4
            · exact ok_root_3_0_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
            · exact ok_root_3_0_10_b1_b6
            · exact ok_root_3_0_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_3_0_10_b1_b8
            · exact ok_root_3_0_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_3_0_10_b1_b10
            · exact ok_root_3_0_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_3_0_10_b1_b12
            · exact ok_root_3_0_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_3_0_10_b1_b14
            · exact ok_root_3_0_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_3_0_10_b1_b16
            · exact ok_root_3_0_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
            · exact ok_root_3_0_10_b1_b18
            · exact ok_root_3_0_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3440)
            · exact ok_root_3_0_10_b1_b20
            · exact ok_root_3_0_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_3_0_10_b1_b22
            · exact ok_root_3_0_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_3_0_10_b1_b24
            · exact ok_root_3_0_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_3_0_10_b1_b26
            · exact ok_root_3_0_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3633)
            · exact ok_root_3_0_10_b1_b28
            · exact ok_root_3_0_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3667)
            · exact ok_root_3_0_10_b1_b30
            · exact ok_root_3_0_10_b1_b31

private theorem ok_root_3_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.l T4_0.r T5_10.l suffix3700 = some suffix3701 := by decide +kernel

private theorem ok_root_3_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.l T4_0.r T5_10.r suffix3701 = some suffix3718 := by decide +kernel

private theorem ok_root_3_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_0.l T5_10.l suffix3718 = some suffix3719 := by decide +kernel

private theorem ok_root_3_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_0.l T5_10.r suffix3719 = some suffix3973 := by decide +kernel

private theorem ok_root_3_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_0.r T5_10.l suffix3973 = some suffix3974 := by decide +kernel

private theorem ok_root_3_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_0.r T5_10.r suffix3974 = some suffix4038 := by decide +kernel

private theorem ok_root_3_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_0.l T5_10.l suffix4038 = some suffix4043 := by decide +kernel

private theorem ok_root_3_0_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix4044 = some suffix4045 := by decide +kernel

private theorem ok_root_3_0_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix4045 = some suffix4077 := by decide +kernel

private theorem ok_root_3_0_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix4077 = some suffix4078 := by decide +kernel

private theorem ok_root_3_0_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix4078 = some suffix4079 := by decide +kernel

private theorem ok_root_3_0_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix4079 = some suffix4104 := by decide +kernel

private theorem ok_root_3_0_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix4104 = some suffix4137 := by decide +kernel

private theorem ok_root_3_0_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_3_0_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix4138 = some suffix4170 := by decide +kernel

private theorem ok_root_3_0_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix4170 = some suffix4170 := by decide +kernel

private theorem ok_root_3_0_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix4170 = some suffix4171 := by decide +kernel

private theorem ok_root_3_0_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix4171 = some suffix4171 := by decide +kernel

private theorem ok_root_3_0_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix4171 = some suffix4172 := by decide +kernel

private theorem ok_root_3_0_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix4172 = some suffix4173 := by decide +kernel

private theorem ok_root_3_0_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix4173 = some suffix4174 := by decide +kernel

private theorem ok_root_3_0_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix4174 = some suffix4175 := by decide +kernel

private theorem ok_root_3_0_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_3_0_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.l T5_10.r.l suffix4176 = some suffix4196 := by decide +kernel

private theorem ok_root_3_0_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.l T5_10.r.r suffix4196 = some suffix4229 := by decide +kernel

private theorem ok_root_3_0_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.r T5_10.r.l suffix4229 = some suffix4230 := by decide +kernel

private theorem ok_root_3_0_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.r T5_10.r.r suffix4230 = some suffix4231 := by decide +kernel

private theorem ok_root_3_0_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.l T5_10.r.l suffix4231 = some suffix4258 := by decide +kernel

private theorem ok_root_3_0_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.l T5_10.r.r suffix4258 = some suffix4291 := by decide +kernel

private theorem ok_root_3_0_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.r T5_10.r.l suffix4291 = some suffix4292 := by decide +kernel

private theorem ok_root_3_0_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.r T5_10.r.r suffix4292 = some suffix4325 := by decide +kernel

private theorem ok_root_3_0_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.l T5_10.r.l suffix4325 = some suffix4326 := by decide +kernel

private theorem ok_root_3_0_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.l T5_10.r.r suffix4326 = some suffix4327 := by decide +kernel

private theorem ok_root_3_0_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.r T5_10.r.l suffix4327 = some suffix4327 := by decide +kernel

private theorem ok_root_3_0_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.r T5_10.r.r suffix4327 = some suffix4328 := by decide +kernel

private theorem ok_root_3_0_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.l T5_10.r.l suffix4328 = some suffix4329 := by decide +kernel

private theorem ok_root_3_0_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.l T5_10.r.r suffix4329 = some suffix4330 := by decide +kernel

private theorem ok_root_3_0_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.r T5_10.r.l suffix4330 = some suffix4331 := by decide +kernel

private theorem ok_root_3_0_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.r T5_10.r.r suffix4331 = some suffix4332 := by decide +kernel

private theorem ok_root_3_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_0.l T5_10.r suffix4043 = some suffix4332 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.l T4_0.l T5_10.r suffix4044 = some suffix4332
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_0_10_b9_b0
            · exact ok_root_3_0_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4078)
            · exact ok_root_3_0_10_b9_b2
            · exact ok_root_3_0_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4104)
            · exact ok_root_3_0_10_b9_b4
            · exact ok_root_3_0_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
            · exact ok_root_3_0_10_b9_b6
            · exact ok_root_3_0_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
            · exact ok_root_3_0_10_b9_b8
            · exact ok_root_3_0_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
            · exact ok_root_3_0_10_b9_b10
            · exact ok_root_3_0_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4173)
            · exact ok_root_3_0_10_b9_b12
            · exact ok_root_3_0_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_3_0_10_b9_b14
            · exact ok_root_3_0_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4325)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
            · exact ok_root_3_0_10_b9_b16
            · exact ok_root_3_0_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
            · exact ok_root_3_0_10_b9_b18
            · exact ok_root_3_0_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_3_0_10_b9_b20
            · exact ok_root_3_0_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4292)
            · exact ok_root_3_0_10_b9_b22
            · exact ok_root_3_0_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4328)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4326)
            · exact ok_root_3_0_10_b9_b24
            · exact ok_root_3_0_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4327)
            · exact ok_root_3_0_10_b9_b26
            · exact ok_root_3_0_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4329)
            · exact ok_root_3_0_10_b9_b28
            · exact ok_root_3_0_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
            · exact ok_root_3_0_10_b9_b30
            · exact ok_root_3_0_10_b9_b31

private theorem ok_root_3_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_0.r T5_10.l suffix4332 = some suffix4332 := by decide +kernel

private theorem ok_root_3_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_0.r T5_10.r suffix4332 = some suffix4341 := by decide +kernel

private theorem ok_root_3_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_0.l T5_10.l suffix4341 = some suffix4344 := by decide +kernel

private theorem ok_root_3_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_0.l T5_10.r suffix4344 = some suffix4545 := by decide +kernel

private theorem ok_root_3_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_0.r T5_10.l suffix4545 = some suffix4546 := by decide +kernel

private theorem ok_root_3_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_0.r T5_10.r suffix4546 = some suffix4619 := by decide +kernel

private theorem ok_root_3_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_0.l T5_10.l suffix4619 = some suffix4622 := by decide +kernel

private theorem ok_root_3_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_0.l T5_10.r suffix4622 = some suffix4697 := by decide +kernel

private theorem ok_root_3_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_0.r T5_10.l suffix4697 = some suffix4697 := by decide +kernel

private theorem ok_root_3_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_0.r T5_10.r suffix4697 = some suffix4698 := by decide +kernel

private theorem ok_root_3_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_0.l T5_10.l suffix4698 = some suffix4698 := by decide +kernel

private theorem ok_root_3_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_0.l T5_10.r suffix4698 = some suffix4715 := by decide +kernel

private theorem ok_root_3_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_0.r T5_10.l suffix4715 = some suffix4715 := by decide +kernel

private theorem ok_root_3_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_0.r T5_10.r suffix4715 = some suffix4719 := by decide +kernel

private theorem ok_root_3_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_0.l T5_10.l suffix4719 = some suffix4721 := by decide +kernel

private theorem ok_root_3_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_0.l T5_10.r suffix4721 = some suffix4803 := by decide +kernel

private theorem ok_root_3_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_0.r T5_10.l suffix4803 = some suffix4803 := by decide +kernel

private theorem ok_root_3_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_0.r T5_10.r suffix4803 = some suffix4806 := by decide +kernel

private theorem ok_root_3_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_0.l T5_10.l suffix4806 = some suffix4807 := by decide +kernel

private theorem ok_root_3_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_0.l T5_10.r suffix4807 = some suffix4898 := by decide +kernel

private theorem ok_root_3_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_0.r T5_10.l suffix4898 = some suffix4898 := by decide +kernel

private theorem ok_root_3_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_0.r T5_10.r suffix4898 = some suffix4905 := by decide +kernel

private theorem ok_root_3_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_0.v).add T5_10.v) T1_3 T2_8 T3_3 T4_0 T5_10 suffix2887 = some suffix4905 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_0 T5_10 suffix2888 = some suffix4905
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_3_0_10_b0
            · exact ok_root_3_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_3_0_10_b2
            · exact ok_root_3_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3719)
            · exact ok_root_3_0_10_b4
            · exact ok_root_3_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3974)
            · exact ok_root_3_0_10_b6
            · exact ok_root_3_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_3_0_10_b8
            · exact ok_root_3_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
            · exact ok_root_3_0_10_b10
            · exact ok_root_3_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_3_0_10_b12
            · exact ok_root_3_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
            · exact ok_root_3_0_10_b14
            · exact ok_root_3_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4622)
            · exact ok_root_3_0_10_b16
            · exact ok_root_3_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4697)
            · exact ok_root_3_0_10_b18
            · exact ok_root_3_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
            · exact ok_root_3_0_10_b20
            · exact ok_root_3_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_3_0_10_b22
            · exact ok_root_3_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4721)
            · exact ok_root_3_0_10_b24
            · exact ok_root_3_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
            · exact ok_root_3_0_10_b26
            · exact ok_root_3_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4807)
            · exact ok_root_3_0_10_b28
            · exact ok_root_3_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_3_0_10_b30
            · exact ok_root_3_0_10_b31

private theorem ok_root_3_0_11_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix4907 = some suffix4940 := by decide +kernel

private theorem ok_root_3_0_11_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix4940 = some suffix4973 := by decide +kernel

private theorem ok_root_3_0_11_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix4973 = some suffix5006 := by decide +kernel

private theorem ok_root_3_0_11_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix5006 = some suffix5039 := by decide +kernel

private theorem ok_root_3_0_11_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix5039 = some suffix5072 := by decide +kernel

private theorem ok_root_3_0_11_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix5072 = some suffix5105 := by decide +kernel

private theorem ok_root_3_0_11_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix5105 = some suffix5138 := by decide +kernel

private theorem ok_root_3_0_11_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix5138 = some suffix5171 := by decide +kernel

private theorem ok_root_3_0_11_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix5171 = some suffix5204 := by decide +kernel

private theorem ok_root_3_0_11_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix5204 = some suffix5237 := by decide +kernel

private theorem ok_root_3_0_11_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix5237 = some suffix5270 := by decide +kernel

private theorem ok_root_3_0_11_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix5270 = some suffix5303 := by decide +kernel

private theorem ok_root_3_0_11_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix5303 = some suffix5336 := by decide +kernel

private theorem ok_root_3_0_11_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix5336 = some suffix5369 := by decide +kernel

private theorem ok_root_3_0_11_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix5369 = some suffix5402 := by decide +kernel

private theorem ok_root_3_0_11_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix5402 = some suffix5435 := by decide +kernel

private theorem ok_root_3_0_11_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.l suffix5435 = some suffix5468 := by decide +kernel

private theorem ok_root_3_0_11_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.l T5_11.l.r suffix5468 = some suffix5469 := by decide +kernel

private theorem ok_root_3_0_11_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.l suffix5469 = some suffix5502 := by decide +kernel

private theorem ok_root_3_0_11_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.l.r T5_11.l.r suffix5502 = some suffix5503 := by decide +kernel

private theorem ok_root_3_0_11_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.l suffix5503 = some suffix5536 := by decide +kernel

private theorem ok_root_3_0_11_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.l T5_11.l.r suffix5536 = some suffix5537 := by decide +kernel

private theorem ok_root_3_0_11_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.l suffix5537 = some suffix5570 := by decide +kernel

private theorem ok_root_3_0_11_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.l.r T5_11.l.r suffix5570 = some suffix5603 := by decide +kernel

private theorem ok_root_3_0_11_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.l suffix5603 = some suffix5636 := by decide +kernel

private theorem ok_root_3_0_11_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.l T5_11.l.r suffix5636 = some suffix5637 := by decide +kernel

private theorem ok_root_3_0_11_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.l suffix5637 = some suffix5670 := by decide +kernel

private theorem ok_root_3_0_11_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.l.r T5_11.l.r suffix5670 = some suffix5671 := by decide +kernel

private theorem ok_root_3_0_11_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.l suffix5671 = some suffix5704 := by decide +kernel

private theorem ok_root_3_0_11_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.l T5_11.l.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_3_0_11_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.l suffix5737 = some suffix5770 := by decide +kernel

private theorem ok_root_3_0_11_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.l.r T5_11.l.r suffix5770 = some suffix5803 := by decide +kernel

private theorem ok_root_3_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_0.l T5_11.l suffix4906 = some suffix5803 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_0.l T5_11.l suffix4907 = some suffix5803
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4940)
            · exact ok_root_3_0_11_b0_b0
            · exact ok_root_3_0_11_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
            · exact ok_root_3_0_11_b0_b2
            · exact ok_root_3_0_11_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_3_0_11_b0_b4
            · exact ok_root_3_0_11_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5138)
            · exact ok_root_3_0_11_b0_b6
            · exact ok_root_3_0_11_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5204)
            · exact ok_root_3_0_11_b0_b8
            · exact ok_root_3_0_11_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
            · exact ok_root_3_0_11_b0_b10
            · exact ok_root_3_0_11_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_3_0_11_b0_b12
            · exact ok_root_3_0_11_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5402)
            · exact ok_root_3_0_11_b0_b14
            · exact ok_root_3_0_11_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5468)
            · exact ok_root_3_0_11_b0_b16
            · exact ok_root_3_0_11_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5502)
            · exact ok_root_3_0_11_b0_b18
            · exact ok_root_3_0_11_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5536)
            · exact ok_root_3_0_11_b0_b20
            · exact ok_root_3_0_11_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_3_0_11_b0_b22
            · exact ok_root_3_0_11_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
            · exact ok_root_3_0_11_b0_b24
            · exact ok_root_3_0_11_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
            · exact ok_root_3_0_11_b0_b26
            · exact ok_root_3_0_11_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_3_0_11_b0_b28
            · exact ok_root_3_0_11_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5770)
            · exact ok_root_3_0_11_b0_b30
            · exact ok_root_3_0_11_b0_b31

private theorem ok_root_3_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_0.l T5_11.r suffix5803 = some suffix5893 := by decide +kernel

private theorem ok_root_3_0_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix5894 = some suffix5927 := by decide +kernel

private theorem ok_root_3_0_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix5927 = some suffix5960 := by decide +kernel

private theorem ok_root_3_0_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix5960 = some suffix5961 := by decide +kernel

private theorem ok_root_3_0_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix5961 = some suffix5962 := by decide +kernel

private theorem ok_root_3_0_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix5962 = some suffix5995 := by decide +kernel

private theorem ok_root_3_0_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix5995 = some suffix6028 := by decide +kernel

private theorem ok_root_3_0_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix6028 = some suffix6029 := by decide +kernel

private theorem ok_root_3_0_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix6029 = some suffix6030 := by decide +kernel

private theorem ok_root_3_0_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l suffix6030 = some suffix6031 := by decide +kernel

private theorem ok_root_3_0_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r suffix6031 = some suffix6061 := by decide +kernel

private theorem ok_root_3_0_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l suffix6061 = some suffix6062 := by decide +kernel

private theorem ok_root_3_0_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r suffix6062 = some suffix6063 := by decide +kernel

private theorem ok_root_3_0_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l suffix6063 = some suffix6096 := by decide +kernel

private theorem ok_root_3_0_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r suffix6096 = some suffix6129 := by decide +kernel

private theorem ok_root_3_0_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l suffix6129 = some suffix6130 := by decide +kernel

private theorem ok_root_3_0_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r suffix6130 = some suffix6131 := by decide +kernel

private theorem ok_root_3_0_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.l suffix6131 = some suffix6132 := by decide +kernel

private theorem ok_root_3_0_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.r.l T5_11.l.r suffix6132 = some suffix6133 := by decide +kernel

private theorem ok_root_3_0_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.l suffix6133 = some suffix6134 := by decide +kernel

private theorem ok_root_3_0_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_0.r.r T5_11.l.r suffix6134 = some suffix6135 := by decide +kernel

private theorem ok_root_3_0_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.l suffix6135 = some suffix6166 := by decide +kernel

private theorem ok_root_3_0_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.r.l T5_11.l.r suffix6166 = some suffix6198 := by decide +kernel

private theorem ok_root_3_0_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.l suffix6198 = some suffix6199 := by decide +kernel

private theorem ok_root_3_0_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_0.r.r T5_11.l.r suffix6199 = some suffix6200 := by decide +kernel

private theorem ok_root_3_0_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.l suffix6200 = some suffix6201 := by decide +kernel

private theorem ok_root_3_0_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.r.l T5_11.l.r suffix6201 = some suffix6202 := by decide +kernel

private theorem ok_root_3_0_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.l suffix6202 = some suffix6203 := by decide +kernel

private theorem ok_root_3_0_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_0.r.r T5_11.l.r suffix6203 = some suffix6204 := by decide +kernel

private theorem ok_root_3_0_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.l suffix6204 = some suffix6237 := by decide +kernel

private theorem ok_root_3_0_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.r.l T5_11.l.r suffix6237 = some suffix6270 := by decide +kernel

private theorem ok_root_3_0_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.l suffix6270 = some suffix6271 := by decide +kernel

private theorem ok_root_3_0_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_0.r.r T5_11.l.r suffix6271 = some suffix6272 := by decide +kernel

private theorem ok_root_3_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_0.r T5_11.l suffix5893 = some suffix6272 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_0.r T5_11.l suffix5894 = some suffix6272
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6030)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
            · exact ok_root_3_0_11_b2_b0
            · exact ok_root_3_0_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_3_0_11_b2_b2
            · exact ok_root_3_0_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5995)
            · exact ok_root_3_0_11_b2_b4
            · exact ok_root_3_0_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6029)
            · exact ok_root_3_0_11_b2_b6
            · exact ok_root_3_0_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6031)
            · exact ok_root_3_0_11_b2_b8
            · exact ok_root_3_0_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6062)
            · exact ok_root_3_0_11_b2_b10
            · exact ok_root_3_0_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
            · exact ok_root_3_0_11_b2_b12
            · exact ok_root_3_0_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
            · exact ok_root_3_0_11_b2_b14
            · exact ok_root_3_0_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6200)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6132)
            · exact ok_root_3_0_11_b2_b16
            · exact ok_root_3_0_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6134)
            · exact ok_root_3_0_11_b2_b18
            · exact ok_root_3_0_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6166)
            · exact ok_root_3_0_11_b2_b20
            · exact ok_root_3_0_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6199)
            · exact ok_root_3_0_11_b2_b22
            · exact ok_root_3_0_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
            · exact ok_root_3_0_11_b2_b24
            · exact ok_root_3_0_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_3_0_11_b2_b26
            · exact ok_root_3_0_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
            · exact ok_root_3_0_11_b2_b28
            · exact ok_root_3_0_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6271)
            · exact ok_root_3_0_11_b2_b30
            · exact ok_root_3_0_11_b2_b31

private theorem ok_root_3_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_0.r T5_11.r suffix6272 = some suffix6369 := by decide +kernel

private theorem ok_root_3_0_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.l suffix6370 = some suffix6402 := by decide +kernel

private theorem ok_root_3_0_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.r suffix6402 = some suffix6403 := by decide +kernel

private theorem ok_root_3_0_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.l suffix6403 = some suffix6436 := by decide +kernel

private theorem ok_root_3_0_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.r suffix6436 = some suffix6469 := by decide +kernel

private theorem ok_root_3_0_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.l suffix6469 = some suffix6470 := by decide +kernel

private theorem ok_root_3_0_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.r suffix6470 = some suffix6471 := by decide +kernel

private theorem ok_root_3_0_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.l suffix6471 = some suffix6472 := by decide +kernel

private theorem ok_root_3_0_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.r suffix6472 = some suffix6473 := by decide +kernel

private theorem ok_root_3_0_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.l suffix6473 = some suffix6506 := by decide +kernel

private theorem ok_root_3_0_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.r suffix6506 = some suffix6536 := by decide +kernel

private theorem ok_root_3_0_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.l suffix6536 = some suffix6569 := by decide +kernel

private theorem ok_root_3_0_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.r suffix6569 = some suffix6602 := by decide +kernel

private theorem ok_root_3_0_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.l suffix6602 = some suffix6603 := by decide +kernel

private theorem ok_root_3_0_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.r suffix6603 = some suffix6604 := by decide +kernel

private theorem ok_root_3_0_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.l suffix6604 = some suffix6634 := by decide +kernel

private theorem ok_root_3_0_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.r suffix6634 = some suffix6660 := by decide +kernel

private theorem ok_root_3_0_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.l suffix6660 = some suffix6661 := by decide +kernel

private theorem ok_root_3_0_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.l.l T5_11.l.r suffix6661 = some suffix6662 := by decide +kernel

private theorem ok_root_3_0_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.l suffix6662 = some suffix6692 := by decide +kernel

private theorem ok_root_3_0_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.l.r T5_11.l.r suffix6692 = some suffix6693 := by decide +kernel

private theorem ok_root_3_0_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.l suffix6693 = some suffix6694 := by decide +kernel

private theorem ok_root_3_0_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.l.l T5_11.l.r suffix6694 = some suffix6694 := by decide +kernel

private theorem ok_root_3_0_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.l suffix6694 = some suffix6695 := by decide +kernel

private theorem ok_root_3_0_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.l.r T5_11.l.r suffix6695 = some suffix6696 := by decide +kernel

private theorem ok_root_3_0_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.l suffix6696 = some suffix6729 := by decide +kernel

private theorem ok_root_3_0_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.l.l T5_11.l.r suffix6729 = some suffix6759 := by decide +kernel

private theorem ok_root_3_0_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.l suffix6759 = some suffix6792 := by decide +kernel

private theorem ok_root_3_0_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.l.r T5_11.l.r suffix6792 = some suffix6825 := by decide +kernel

private theorem ok_root_3_0_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.l suffix6825 = some suffix6826 := by decide +kernel

private theorem ok_root_3_0_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.l.l T5_11.l.r suffix6826 = some suffix6827 := by decide +kernel

private theorem ok_root_3_0_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.l suffix6827 = some suffix6853 := by decide +kernel

private theorem ok_root_3_0_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.l.r T5_11.l.r suffix6853 = some suffix6875 := by decide +kernel

private theorem ok_root_3_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_0.l T5_11.l suffix6369 = some suffix6875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.r T4_0.l T5_11.l suffix6370 = some suffix6875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6660)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6402)
            · exact ok_root_3_0_11_b4_b0
            · exact ok_root_3_0_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6436)
            · exact ok_root_3_0_11_b4_b2
            · exact ok_root_3_0_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6470)
            · exact ok_root_3_0_11_b4_b4
            · exact ok_root_3_0_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6472)
            · exact ok_root_3_0_11_b4_b6
            · exact ok_root_3_0_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6506)
            · exact ok_root_3_0_11_b4_b8
            · exact ok_root_3_0_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6569)
            · exact ok_root_3_0_11_b4_b10
            · exact ok_root_3_0_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
            · exact ok_root_3_0_11_b4_b12
            · exact ok_root_3_0_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6634)
            · exact ok_root_3_0_11_b4_b14
            · exact ok_root_3_0_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_3_0_11_b4_b16
            · exact ok_root_3_0_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_3_0_11_b4_b18
            · exact ok_root_3_0_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6694)
            · exact ok_root_3_0_11_b4_b20
            · exact ok_root_3_0_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6695)
            · exact ok_root_3_0_11_b4_b22
            · exact ok_root_3_0_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6825)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6729)
            · exact ok_root_3_0_11_b4_b24
            · exact ok_root_3_0_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6792)
            · exact ok_root_3_0_11_b4_b26
            · exact ok_root_3_0_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6827)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
            · exact ok_root_3_0_11_b4_b28
            · exact ok_root_3_0_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
            · exact ok_root_3_0_11_b4_b30
            · exact ok_root_3_0_11_b4_b31

private theorem ok_root_3_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_0.l T5_11.r suffix6875 = some suffix6891 := by decide +kernel

private theorem ok_root_3_0_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.l suffix6892 = some suffix6925 := by decide +kernel

private theorem ok_root_3_0_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.r suffix6925 = some suffix6958 := by decide +kernel

private theorem ok_root_3_0_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.l suffix6958 = some suffix6959 := by decide +kernel

private theorem ok_root_3_0_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.r suffix6959 = some suffix6986 := by decide +kernel

private theorem ok_root_3_0_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.l suffix6986 = some suffix6987 := by decide +kernel

private theorem ok_root_3_0_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.r suffix6987 = some suffix7010 := by decide +kernel

private theorem ok_root_3_0_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.l suffix7010 = some suffix7011 := by decide +kernel

private theorem ok_root_3_0_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.r suffix7011 = some suffix7021 := by decide +kernel

private theorem ok_root_3_0_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.l suffix7021 = some suffix7054 := by decide +kernel

private theorem ok_root_3_0_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.r suffix7054 = some suffix7087 := by decide +kernel

private theorem ok_root_3_0_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.l suffix7087 = some suffix7088 := by decide +kernel

private theorem ok_root_3_0_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.r suffix7088 = some suffix7121 := by decide +kernel

private theorem ok_root_3_0_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.l suffix7121 = some suffix7154 := by decide +kernel

private theorem ok_root_3_0_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.r suffix7154 = some suffix7187 := by decide +kernel

private theorem ok_root_3_0_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.l suffix7187 = some suffix7202 := by decide +kernel

private theorem ok_root_3_0_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.r suffix7202 = some suffix7233 := by decide +kernel

private theorem ok_root_3_0_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.l suffix7233 = some suffix7259 := by decide +kernel

private theorem ok_root_3_0_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.l.r suffix7259 = some suffix7260 := by decide +kernel

private theorem ok_root_3_0_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.l suffix7260 = some suffix7261 := by decide +kernel

private theorem ok_root_3_0_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.l.r suffix7261 = some suffix7262 := by decide +kernel

private theorem ok_root_3_0_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.l suffix7262 = some suffix7263 := by decide +kernel

private theorem ok_root_3_0_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.l.r suffix7263 = some suffix7264 := by decide +kernel

private theorem ok_root_3_0_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.l suffix7264 = some suffix7265 := by decide +kernel

private theorem ok_root_3_0_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.l.r suffix7265 = some suffix7266 := by decide +kernel

private theorem ok_root_3_0_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.l suffix7266 = some suffix7299 := by decide +kernel

private theorem ok_root_3_0_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.l.r suffix7299 = some suffix7332 := by decide +kernel

private theorem ok_root_3_0_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.l suffix7332 = some suffix7333 := by decide +kernel

private theorem ok_root_3_0_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.l.r suffix7333 = some suffix7364 := by decide +kernel

private theorem ok_root_3_0_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.l suffix7364 = some suffix7391 := by decide +kernel

private theorem ok_root_3_0_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.l.r suffix7391 = some suffix7423 := by decide +kernel

private theorem ok_root_3_0_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.l suffix7423 = some suffix7424 := by decide +kernel

private theorem ok_root_3_0_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.l.r suffix7424 = some suffix7448 := by decide +kernel

private theorem ok_root_3_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_0.r T5_11.l suffix6891 = some suffix7448 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.r T4_0.r T5_11.l suffix6892 = some suffix7448
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6986)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6925)
            · exact ok_root_3_0_11_b6_b0
            · exact ok_root_3_0_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
            · exact ok_root_3_0_11_b6_b2
            · exact ok_root_3_0_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6987)
            · exact ok_root_3_0_11_b6_b4
            · exact ok_root_3_0_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
            · exact ok_root_3_0_11_b6_b6
            · exact ok_root_3_0_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7054)
            · exact ok_root_3_0_11_b6_b8
            · exact ok_root_3_0_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7088)
            · exact ok_root_3_0_11_b6_b10
            · exact ok_root_3_0_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7154)
            · exact ok_root_3_0_11_b6_b12
            · exact ok_root_3_0_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_3_0_11_b6_b14
            · exact ok_root_3_0_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7259)
            · exact ok_root_3_0_11_b6_b16
            · exact ok_root_3_0_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7261)
            · exact ok_root_3_0_11_b6_b18
            · exact ok_root_3_0_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_3_0_11_b6_b20
            · exact ok_root_3_0_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_3_0_11_b6_b22
            · exact ok_root_3_0_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_3_0_11_b6_b24
            · exact ok_root_3_0_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7333)
            · exact ok_root_3_0_11_b6_b26
            · exact ok_root_3_0_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7391)
            · exact ok_root_3_0_11_b6_b28
            · exact ok_root_3_0_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7424)
            · exact ok_root_3_0_11_b6_b30
            · exact ok_root_3_0_11_b6_b31

private theorem ok_root_3_0_11_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.r.l suffix7449 = some suffix7481 := by decide +kernel

private theorem ok_root_3_0_11_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.l T5_11.r.r suffix7481 = some suffix7482 := by decide +kernel

private theorem ok_root_3_0_11_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.r.l suffix7482 = some suffix7499 := by decide +kernel

private theorem ok_root_3_0_11_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.l T3_3.r.l T4_0.r.r T5_11.r.r suffix7499 = some suffix7500 := by decide +kernel

private theorem ok_root_3_0_11_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.r.l suffix7500 = some suffix7501 := by decide +kernel

private theorem ok_root_3_0_11_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.l T5_11.r.r suffix7501 = some suffix7502 := by decide +kernel

private theorem ok_root_3_0_11_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.r.l suffix7502 = some suffix7503 := by decide +kernel

private theorem ok_root_3_0_11_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.l T3_3.r.r T4_0.r.r T5_11.r.r suffix7503 = some suffix7504 := by decide +kernel

private theorem ok_root_3_0_11_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.r.l suffix7504 = some suffix7537 := by decide +kernel

private theorem ok_root_3_0_11_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.l T5_11.r.r suffix7537 = some suffix7538 := by decide +kernel

private theorem ok_root_3_0_11_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.r.l suffix7538 = some suffix7571 := by decide +kernel

private theorem ok_root_3_0_11_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.r T3_3.r.l T4_0.r.r T5_11.r.r suffix7571 = some suffix7572 := by decide +kernel

private theorem ok_root_3_0_11_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.r.l suffix7572 = some suffix7594 := by decide +kernel

private theorem ok_root_3_0_11_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.l T5_11.r.r suffix7594 = some suffix7595 := by decide +kernel

private theorem ok_root_3_0_11_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.r.l suffix7595 = some suffix7621 := by decide +kernel

private theorem ok_root_3_0_11_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.l T2_8.l.r T3_3.r.r T4_0.r.r T5_11.r.r suffix7621 = some suffix7622 := by decide +kernel

private theorem ok_root_3_0_11_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.r.l suffix7622 = some suffix7623 := by decide +kernel

private theorem ok_root_3_0_11_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.l T5_11.r.r suffix7623 = some suffix7624 := by decide +kernel

private theorem ok_root_3_0_11_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.r.l suffix7624 = some suffix7625 := by decide +kernel

private theorem ok_root_3_0_11_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.l T3_3.r.l T4_0.r.r T5_11.r.r suffix7625 = some suffix7626 := by decide +kernel

private theorem ok_root_3_0_11_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.r.l suffix7626 = some suffix7627 := by decide +kernel

private theorem ok_root_3_0_11_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.l T5_11.r.r suffix7627 = some suffix7627 := by decide +kernel

private theorem ok_root_3_0_11_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.r.l suffix7627 = some suffix7628 := by decide +kernel

private theorem ok_root_3_0_11_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.l T3_3.r.r T4_0.r.r T5_11.r.r suffix7628 = some suffix7629 := by decide +kernel

private theorem ok_root_3_0_11_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.r.l suffix7629 = some suffix7662 := by decide +kernel

private theorem ok_root_3_0_11_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.l T5_11.r.r suffix7662 = some suffix7663 := by decide +kernel

private theorem ok_root_3_0_11_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.r.l suffix7663 = some suffix7692 := by decide +kernel

private theorem ok_root_3_0_11_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.r T3_3.r.l T4_0.r.r T5_11.r.r suffix7692 = some suffix7693 := by decide +kernel

private theorem ok_root_3_0_11_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.r.l suffix7693 = some suffix7714 := by decide +kernel

private theorem ok_root_3_0_11_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.l T5_11.r.r suffix7714 = some suffix7715 := by decide +kernel

private theorem ok_root_3_0_11_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.r.l suffix7715 = some suffix7735 := by decide +kernel

private theorem ok_root_3_0_11_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_3.l.r T2_8.l.r T3_3.r.r T4_0.r.r T5_11.r.r suffix7735 = some suffix7736 := by decide +kernel

private theorem ok_root_3_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_0.r T5_11.r suffix7448 = some suffix7736 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.r T4_0.r T5_11.r suffix7449 = some suffix7736
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7622)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7504)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7481)
            · exact ok_root_3_0_11_b7_b0
            · exact ok_root_3_0_11_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_3_0_11_b7_b2
            · exact ok_root_3_0_11_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
            · exact ok_root_3_0_11_b7_b4
            · exact ok_root_3_0_11_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7503)
            · exact ok_root_3_0_11_b7_b6
            · exact ok_root_3_0_11_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7537)
            · exact ok_root_3_0_11_b7_b8
            · exact ok_root_3_0_11_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_3_0_11_b7_b10
            · exact ok_root_3_0_11_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7594)
            · exact ok_root_3_0_11_b7_b12
            · exact ok_root_3_0_11_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7621)
            · exact ok_root_3_0_11_b7_b14
            · exact ok_root_3_0_11_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7629)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7623)
            · exact ok_root_3_0_11_b7_b16
            · exact ok_root_3_0_11_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7625)
            · exact ok_root_3_0_11_b7_b18
            · exact ok_root_3_0_11_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7627)
            · exact ok_root_3_0_11_b7_b20
            · exact ok_root_3_0_11_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_3_0_11_b7_b22
            · exact ok_root_3_0_11_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7662)
            · exact ok_root_3_0_11_b7_b24
            · exact ok_root_3_0_11_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
            · exact ok_root_3_0_11_b7_b26
            · exact ok_root_3_0_11_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
            · exact ok_root_3_0_11_b7_b28
            · exact ok_root_3_0_11_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
            · exact ok_root_3_0_11_b7_b30
            · exact ok_root_3_0_11_b7_b31

private theorem ok_root_3_0_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix7737 = some suffix7770 := by decide +kernel

private theorem ok_root_3_0_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix7770 = some suffix7771 := by decide +kernel

private theorem ok_root_3_0_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix7771 = some suffix7772 := by decide +kernel

private theorem ok_root_3_0_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix7772 = some suffix7773 := by decide +kernel

private theorem ok_root_3_0_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix7773 = some suffix7806 := by decide +kernel

private theorem ok_root_3_0_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix7806 = some suffix7837 := by decide +kernel

private theorem ok_root_3_0_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix7837 = some suffix7870 := by decide +kernel

private theorem ok_root_3_0_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix7870 = some suffix7903 := by decide +kernel

private theorem ok_root_3_0_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix7903 = some suffix7904 := by decide +kernel

private theorem ok_root_3_0_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix7904 = some suffix7905 := by decide +kernel

private theorem ok_root_3_0_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix7905 = some suffix7906 := by decide +kernel

private theorem ok_root_3_0_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix7906 = some suffix7907 := by decide +kernel

private theorem ok_root_3_0_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix7907 = some suffix7908 := by decide +kernel

private theorem ok_root_3_0_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix7908 = some suffix7909 := by decide +kernel

private theorem ok_root_3_0_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix7909 = some suffix7910 := by decide +kernel

private theorem ok_root_3_0_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix7910 = some suffix7911 := by decide +kernel

private theorem ok_root_3_0_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.l T5_11.l.l suffix7911 = some suffix7944 := by decide +kernel

private theorem ok_root_3_0_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.l T5_11.l.r suffix7944 = some suffix7945 := by decide +kernel

private theorem ok_root_3_0_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.r T5_11.l.l suffix7945 = some suffix7946 := by decide +kernel

private theorem ok_root_3_0_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_0.l.r T5_11.l.r suffix7946 = some suffix7947 := by decide +kernel

private theorem ok_root_3_0_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.l T5_11.l.l suffix7947 = some suffix7980 := by decide +kernel

private theorem ok_root_3_0_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.l T5_11.l.r suffix7980 = some suffix8012 := by decide +kernel

private theorem ok_root_3_0_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.r T5_11.l.l suffix8012 = some suffix8045 := by decide +kernel

private theorem ok_root_3_0_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_0.l.r T5_11.l.r suffix8045 = some suffix8078 := by decide +kernel

private theorem ok_root_3_0_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.l T5_11.l.l suffix8078 = some suffix8079 := by decide +kernel

private theorem ok_root_3_0_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.l T5_11.l.r suffix8079 = some suffix8080 := by decide +kernel

private theorem ok_root_3_0_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.r T5_11.l.l suffix8080 = some suffix8081 := by decide +kernel

private theorem ok_root_3_0_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_0.l.r T5_11.l.r suffix8081 = some suffix8082 := by decide +kernel

private theorem ok_root_3_0_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.l T5_11.l.l suffix8082 = some suffix8083 := by decide +kernel

private theorem ok_root_3_0_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.l T5_11.l.r suffix8083 = some suffix8084 := by decide +kernel

private theorem ok_root_3_0_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.r T5_11.l.l suffix8084 = some suffix8085 := by decide +kernel

private theorem ok_root_3_0_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_0.l.r T5_11.l.r suffix8085 = some suffix8086 := by decide +kernel

private theorem ok_root_3_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_0.l T5_11.l suffix7736 = some suffix8086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.l T4_0.l T5_11.l suffix7737 = some suffix8086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
            · exact ok_root_3_0_11_b8_b0
            · exact ok_root_3_0_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7772)
            · exact ok_root_3_0_11_b8_b2
            · exact ok_root_3_0_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7806)
            · exact ok_root_3_0_11_b8_b4
            · exact ok_root_3_0_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7870)
            · exact ok_root_3_0_11_b8_b6
            · exact ok_root_3_0_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7904)
            · exact ok_root_3_0_11_b8_b8
            · exact ok_root_3_0_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7906)
            · exact ok_root_3_0_11_b8_b10
            · exact ok_root_3_0_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7908)
            · exact ok_root_3_0_11_b8_b12
            · exact ok_root_3_0_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7910)
            · exact ok_root_3_0_11_b8_b14
            · exact ok_root_3_0_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
            · exact ok_root_3_0_11_b8_b16
            · exact ok_root_3_0_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
            · exact ok_root_3_0_11_b8_b18
            · exact ok_root_3_0_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7980)
            · exact ok_root_3_0_11_b8_b20
            · exact ok_root_3_0_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8045)
            · exact ok_root_3_0_11_b8_b22
            · exact ok_root_3_0_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
            · exact ok_root_3_0_11_b8_b24
            · exact ok_root_3_0_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_3_0_11_b8_b26
            · exact ok_root_3_0_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8083)
            · exact ok_root_3_0_11_b8_b28
            · exact ok_root_3_0_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
            · exact ok_root_3_0_11_b8_b30
            · exact ok_root_3_0_11_b8_b31

private theorem ok_root_3_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_0.l T5_11.r suffix8086 = some suffix8101 := by decide +kernel

private theorem ok_root_3_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_0.r T5_11.l suffix8101 = some suffix8210 := by decide +kernel

private theorem ok_root_3_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_0.r T5_11.r suffix8210 = some suffix8225 := by decide +kernel

private theorem ok_root_3_0_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.l.l T5_11.l.l suffix8226 = some suffix8259 := by decide +kernel

private theorem ok_root_3_0_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.l.l T5_11.l.r suffix8259 = some suffix8260 := by decide +kernel

private theorem ok_root_3_0_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.l.r T5_11.l.l suffix8260 = some suffix8293 := by decide +kernel

private theorem ok_root_3_0_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.l.r T5_11.l.r suffix8293 = some suffix8326 := by decide +kernel

private theorem ok_root_3_0_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.l.l T5_11.l.l suffix8326 = some suffix8327 := by decide +kernel

private theorem ok_root_3_0_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.l.l T5_11.l.r suffix8327 = some suffix8328 := by decide +kernel

private theorem ok_root_3_0_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.l.r T5_11.l.l suffix8328 = some suffix8361 := by decide +kernel

private theorem ok_root_3_0_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.l.r T5_11.l.r suffix8361 = some suffix8388 := by decide +kernel

private theorem ok_root_3_0_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.l.l T5_11.l.l suffix8388 = some suffix8389 := by decide +kernel

private theorem ok_root_3_0_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.l.l T5_11.l.r suffix8389 = some suffix8390 := by decide +kernel

private theorem ok_root_3_0_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.l.r T5_11.l.l suffix8390 = some suffix8391 := by decide +kernel

private theorem ok_root_3_0_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.l.r T5_11.l.r suffix8391 = some suffix8392 := by decide +kernel

private theorem ok_root_3_0_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.l.l T5_11.l.l suffix8392 = some suffix8393 := by decide +kernel

private theorem ok_root_3_0_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.l.l T5_11.l.r suffix8393 = some suffix8394 := by decide +kernel

private theorem ok_root_3_0_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.l.r T5_11.l.l suffix8394 = some suffix8395 := by decide +kernel

private theorem ok_root_3_0_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.l.r T5_11.l.r suffix8395 = some suffix8396 := by decide +kernel

private theorem ok_root_3_0_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.l.l T5_11.l.l suffix8396 = some suffix8429 := by decide +kernel

private theorem ok_root_3_0_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.l.l T5_11.l.r suffix8429 = some suffix8457 := by decide +kernel

private theorem ok_root_3_0_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.l.r T5_11.l.l suffix8457 = some suffix8490 := by decide +kernel

private theorem ok_root_3_0_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.l.r T5_11.l.r suffix8490 = some suffix8523 := by decide +kernel

private theorem ok_root_3_0_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.l.l T5_11.l.l suffix8523 = some suffix8524 := by decide +kernel

private theorem ok_root_3_0_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.l.l T5_11.l.r suffix8524 = some suffix8525 := by decide +kernel

private theorem ok_root_3_0_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.l.r T5_11.l.l suffix8525 = some suffix8558 := by decide +kernel

private theorem ok_root_3_0_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.l.r T5_11.l.r suffix8558 = some suffix8590 := by decide +kernel

private theorem ok_root_3_0_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.l.l T5_11.l.l suffix8590 = some suffix8617 := by decide +kernel

private theorem ok_root_3_0_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.l.l T5_11.l.r suffix8617 = some suffix8618 := by decide +kernel

private theorem ok_root_3_0_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.l.r T5_11.l.l suffix8618 = some suffix8651 := by decide +kernel

private theorem ok_root_3_0_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.l.r T5_11.l.r suffix8651 = some suffix8682 := by decide +kernel

private theorem ok_root_3_0_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.l.l T5_11.l.l suffix8682 = some suffix8683 := by decide +kernel

private theorem ok_root_3_0_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.l.l T5_11.l.r suffix8683 = some suffix8684 := by decide +kernel

private theorem ok_root_3_0_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.l.r T5_11.l.l suffix8684 = some suffix8715 := by decide +kernel

private theorem ok_root_3_0_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.l.r T5_11.l.r suffix8715 = some suffix8739 := by decide +kernel

private theorem ok_root_3_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_0.l T5_11.l suffix8225 = some suffix8739 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.r T4_0.l T5_11.l suffix8226 = some suffix8739
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8396)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_3_0_11_b12_b0
            · exact ok_root_3_0_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
            · exact ok_root_3_0_11_b12_b2
            · exact ok_root_3_0_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8327)
            · exact ok_root_3_0_11_b12_b4
            · exact ok_root_3_0_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8361)
            · exact ok_root_3_0_11_b12_b6
            · exact ok_root_3_0_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_3_0_11_b12_b8
            · exact ok_root_3_0_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
            · exact ok_root_3_0_11_b12_b10
            · exact ok_root_3_0_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8393)
            · exact ok_root_3_0_11_b12_b12
            · exact ok_root_3_0_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8395)
            · exact ok_root_3_0_11_b12_b14
            · exact ok_root_3_0_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
            · exact ok_root_3_0_11_b12_b16
            · exact ok_root_3_0_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
            · exact ok_root_3_0_11_b12_b18
            · exact ok_root_3_0_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
            · exact ok_root_3_0_11_b12_b20
            · exact ok_root_3_0_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
            · exact ok_root_3_0_11_b12_b22
            · exact ok_root_3_0_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8617)
            · exact ok_root_3_0_11_b12_b24
            · exact ok_root_3_0_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8651)
            · exact ok_root_3_0_11_b12_b26
            · exact ok_root_3_0_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8683)
            · exact ok_root_3_0_11_b12_b28
            · exact ok_root_3_0_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_3_0_11_b12_b30
            · exact ok_root_3_0_11_b12_b31

private theorem ok_root_3_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_0.l T5_11.r suffix8739 = some suffix8754 := by decide +kernel

private theorem ok_root_3_0_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.r.l T5_11.l.l suffix8755 = some suffix8788 := by decide +kernel

private theorem ok_root_3_0_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.r.l T5_11.l.r suffix8788 = some suffix8821 := by decide +kernel

private theorem ok_root_3_0_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.r.r T5_11.l.l suffix8821 = some suffix8834 := by decide +kernel

private theorem ok_root_3_0_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.l T4_0.r.r T5_11.l.r suffix8834 = some suffix8851 := by decide +kernel

private theorem ok_root_3_0_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.r.l T5_11.l.l suffix8851 = some suffix8883 := by decide +kernel

private theorem ok_root_3_0_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.r.l T5_11.l.r suffix8883 = some suffix8916 := by decide +kernel

private theorem ok_root_3_0_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.r.r T5_11.l.l suffix8916 = some suffix8930 := by decide +kernel

private theorem ok_root_3_0_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.l T3_3.r.r T4_0.r.r T5_11.l.r suffix8930 = some suffix8960 := by decide +kernel

private theorem ok_root_3_0_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.r.l T5_11.l.l suffix8960 = some suffix8961 := by decide +kernel

private theorem ok_root_3_0_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.r.l T5_11.l.r suffix8961 = some suffix8962 := by decide +kernel

private theorem ok_root_3_0_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.r.r T5_11.l.l suffix8962 = some suffix8963 := by decide +kernel

private theorem ok_root_3_0_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.l T4_0.r.r T5_11.l.r suffix8963 = some suffix8964 := by decide +kernel

private theorem ok_root_3_0_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.r.l T5_11.l.l suffix8964 = some suffix8978 := by decide +kernel

private theorem ok_root_3_0_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.r.l T5_11.l.r suffix8978 = some suffix8979 := by decide +kernel

private theorem ok_root_3_0_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.r.r T5_11.l.l suffix8979 = some suffix8980 := by decide +kernel

private theorem ok_root_3_0_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.r.r T3_3.r.r T4_0.r.r T5_11.l.r suffix8980 = some suffix8981 := by decide +kernel

private theorem ok_root_3_0_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.r.l T5_11.l.l suffix8981 = some suffix9014 := by decide +kernel

private theorem ok_root_3_0_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.r.l T5_11.l.r suffix9014 = some suffix9047 := by decide +kernel

private theorem ok_root_3_0_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.r.r T5_11.l.l suffix9047 = some suffix9048 := by decide +kernel

private theorem ok_root_3_0_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.l T4_0.r.r T5_11.l.r suffix9048 = some suffix9072 := by decide +kernel

private theorem ok_root_3_0_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.r.l T5_11.l.l suffix9072 = some suffix9105 := by decide +kernel

private theorem ok_root_3_0_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.r.l T5_11.l.r suffix9105 = some suffix9138 := by decide +kernel

private theorem ok_root_3_0_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.r.r T5_11.l.l suffix9138 = some suffix9139 := by decide +kernel

private theorem ok_root_3_0_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.l T3_3.r.r T4_0.r.r T5_11.l.r suffix9139 = some suffix9172 := by decide +kernel

private theorem ok_root_3_0_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.r.l T5_11.l.l suffix9172 = some suffix9189 := by decide +kernel

private theorem ok_root_3_0_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.r.l T5_11.l.r suffix9189 = some suffix9213 := by decide +kernel

private theorem ok_root_3_0_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.r.r T5_11.l.l suffix9213 = some suffix9214 := by decide +kernel

private theorem ok_root_3_0_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.l T4_0.r.r T5_11.l.r suffix9214 = some suffix9215 := by decide +kernel

private theorem ok_root_3_0_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.r.l T5_11.l.l suffix9215 = some suffix9245 := by decide +kernel

private theorem ok_root_3_0_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.r.l T5_11.l.r suffix9245 = some suffix9278 := by decide +kernel

private theorem ok_root_3_0_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.r.r T5_11.l.l suffix9278 = some suffix9279 := by decide +kernel

private theorem ok_root_3_0_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_0.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.r.r T3_3.r.r T4_0.r.r T5_11.l.r suffix9279 = some suffix9298 := by decide +kernel

private theorem ok_root_3_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_0.r T5_11.l suffix8754 = some suffix9298 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.r T4_0.r T5_11.l suffix8755 = some suffix9298
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8981)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
            · exact ok_root_3_0_11_b14_b0
            · exact ok_root_3_0_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_3_0_11_b14_b2
            · exact ok_root_3_0_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
            · exact ok_root_3_0_11_b14_b4
            · exact ok_root_3_0_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_3_0_11_b14_b6
            · exact ok_root_3_0_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
            · exact ok_root_3_0_11_b14_b8
            · exact ok_root_3_0_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
            · exact ok_root_3_0_11_b14_b10
            · exact ok_root_3_0_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_3_0_11_b14_b12
            · exact ok_root_3_0_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8980)
            · exact ok_root_3_0_11_b14_b14
            · exact ok_root_3_0_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9172)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9014)
            · exact ok_root_3_0_11_b14_b16
            · exact ok_root_3_0_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9048)
            · exact ok_root_3_0_11_b14_b18
            · exact ok_root_3_0_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
            · exact ok_root_3_0_11_b14_b20
            · exact ok_root_3_0_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9139)
            · exact ok_root_3_0_11_b14_b22
            · exact ok_root_3_0_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
            · exact ok_root_3_0_11_b14_b24
            · exact ok_root_3_0_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9214)
            · exact ok_root_3_0_11_b14_b26
            · exact ok_root_3_0_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9245)
            · exact ok_root_3_0_11_b14_b28
            · exact ok_root_3_0_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9279)
            · exact ok_root_3_0_11_b14_b30
            · exact ok_root_3_0_11_b14_b31

private theorem ok_root_3_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_0.r T5_11.r suffix9298 = some suffix9538 := by decide +kernel

private theorem ok_root_3_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_0.l T5_11.l suffix9538 = some suffix9564 := by decide +kernel

private theorem ok_root_3_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_0.l T5_11.r suffix9564 = some suffix9565 := by decide +kernel

private theorem ok_root_3_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_0.r T5_11.l suffix9565 = some suffix9580 := by decide +kernel

private theorem ok_root_3_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_0.r T5_11.r suffix9580 = some suffix9581 := by decide +kernel

private theorem ok_root_3_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_0.l T5_11.l suffix9581 = some suffix9597 := by decide +kernel

private theorem ok_root_3_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_0.l T5_11.r suffix9597 = some suffix9598 := by decide +kernel

private theorem ok_root_3_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_0.r T5_11.l suffix9598 = some suffix9613 := by decide +kernel

private theorem ok_root_3_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_0.r T5_11.r suffix9613 = some suffix9624 := by decide +kernel

private theorem ok_root_3_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_0.l T5_11.l suffix9624 = some suffix9721 := by decide +kernel

private theorem ok_root_3_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_0.l T5_11.r suffix9721 = some suffix9722 := by decide +kernel

private theorem ok_root_3_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_0.r T5_11.l suffix9722 = some suffix9737 := by decide +kernel

private theorem ok_root_3_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_0.r T5_11.r suffix9737 = some suffix9738 := by decide +kernel

private theorem ok_root_3_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_0.l T5_11.l suffix9738 = some suffix9960 := by decide +kernel

private theorem ok_root_3_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_0.l T5_11.r suffix9960 = some suffix9971 := by decide +kernel

private theorem ok_root_3_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_0.r T5_11.l suffix9971 = some suffix10068 := by decide +kernel

private theorem ok_root_3_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_0.r T5_11.r suffix10068 = some suffix10095 := by decide +kernel

private theorem ok_root_3_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_0.v).add T5_11.v) T1_3 T2_8 T3_3 T4_0 T5_11 suffix4905 = some suffix10095 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_0 T5_11 suffix4906 = some suffix10095
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9538)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
            · exact ok_root_3_0_11_b0
            · exact ok_root_3_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6272)
            · exact ok_root_3_0_11_b2
            · exact ok_root_3_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6875)
            · exact ok_root_3_0_11_b4
            · exact ok_root_3_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7448)
            · exact ok_root_3_0_11_b6
            · exact ok_root_3_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8086)
            · exact ok_root_3_0_11_b8
            · exact ok_root_3_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
            · exact ok_root_3_0_11_b10
            · exact ok_root_3_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8739)
            · exact ok_root_3_0_11_b12
            · exact ok_root_3_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_3_0_11_b14
            · exact ok_root_3_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9564)
            · exact ok_root_3_0_11_b16
            · exact ok_root_3_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9580)
            · exact ok_root_3_0_11_b18
            · exact ok_root_3_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9597)
            · exact ok_root_3_0_11_b20
            · exact ok_root_3_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9613)
            · exact ok_root_3_0_11_b22
            · exact ok_root_3_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9721)
            · exact ok_root_3_0_11_b24
            · exact ok_root_3_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
            · exact ok_root_3_0_11_b26
            · exact ok_root_3_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9960)
            · exact ok_root_3_0_11_b28
            · exact ok_root_3_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
            · exact ok_root_3_0_11_b30
            · exact ok_root_3_0_11_b31

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2876 = some suffix10095 := by
  have h12 : allH [] run_root_3_0 suffix10095 = some suffix10095 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

private theorem ok_root_3_1 : run_root_3 T4_1 suffix10095 = some suffix10189 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix10189 = some suffix10191 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix10191 = some suffix10191 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix10191 = some suffix10195 := by decide +kernel

private noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_8 T3_3 T4_11 v

private theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix10195 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_6 : run_root_3_11 T5_6 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_7 : run_root_3_11 T5_7 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix10196 = some suffix10196 := by decide +kernel

private theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix10196 = some suffix10199 := by decide +kernel

private theorem ok_root_3_11_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_10.l suffix10200 = some suffix10206 := by decide +kernel

private theorem ok_root_3_11_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_10.r suffix10206 = some suffix10330 := by decide +kernel

private theorem ok_root_3_11_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_10.l suffix10330 = some suffix10454 := by decide +kernel

private theorem ok_root_3_11_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.l suffix10455 = some suffix10488 := by decide +kernel

private theorem ok_root_3_11_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.r suffix10488 = some suffix10521 := by decide +kernel

private theorem ok_root_3_11_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.l suffix10521 = some suffix10554 := by decide +kernel

private theorem ok_root_3_11_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.r suffix10554 = some suffix10587 := by decide +kernel

private theorem ok_root_3_11_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.l suffix10587 = some suffix10608 := by decide +kernel

private theorem ok_root_3_11_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.r suffix10608 = some suffix10633 := by decide +kernel

private theorem ok_root_3_11_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.l suffix10633 = some suffix10664 := by decide +kernel

private theorem ok_root_3_11_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.r suffix10664 = some suffix10697 := by decide +kernel

private theorem ok_root_3_11_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.l suffix10697 = some suffix10730 := by decide +kernel

private theorem ok_root_3_11_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.r suffix10730 = some suffix10763 := by decide +kernel

private theorem ok_root_3_11_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.l suffix10763 = some suffix10796 := by decide +kernel

private theorem ok_root_3_11_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.r suffix10796 = some suffix10829 := by decide +kernel

private theorem ok_root_3_11_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.l suffix10829 = some suffix10852 := by decide +kernel

private theorem ok_root_3_11_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.r suffix10852 = some suffix10877 := by decide +kernel

private theorem ok_root_3_11_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.l suffix10877 = some suffix10910 := by decide +kernel

private theorem ok_root_3_11_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r suffix10910 = some suffix10943 := by decide +kernel

private theorem ok_root_3_11_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.l suffix10943 = some suffix10972 := by decide +kernel

private theorem ok_root_3_11_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_10.r.r suffix10972 = some suffix11005 := by decide +kernel

private theorem ok_root_3_11_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.l suffix11005 = some suffix11036 := by decide +kernel

private theorem ok_root_3_11_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_10.r.r suffix11036 = some suffix11069 := by decide +kernel

private theorem ok_root_3_11_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.l suffix11069 = some suffix11074 := by decide +kernel

private theorem ok_root_3_11_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_10.r.r suffix11074 = some suffix11075 := by decide +kernel

private theorem ok_root_3_11_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.l suffix11075 = some suffix11086 := by decide +kernel

private theorem ok_root_3_11_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_10.r.r suffix11086 = some suffix11115 := by decide +kernel

private theorem ok_root_3_11_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.l suffix11115 = some suffix11148 := by decide +kernel

private theorem ok_root_3_11_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_10.r.r suffix11148 = some suffix11181 := by decide +kernel

private theorem ok_root_3_11_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.l suffix11181 = some suffix11214 := by decide +kernel

private theorem ok_root_3_11_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_10.r.r suffix11214 = some suffix11247 := by decide +kernel

private theorem ok_root_3_11_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.l suffix11247 = some suffix11264 := by decide +kernel

private theorem ok_root_3_11_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_10.r.r suffix11264 = some suffix11289 := by decide +kernel

private theorem ok_root_3_11_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.l suffix11289 = some suffix11320 := by decide +kernel

private theorem ok_root_3_11_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11320 = some suffix11353 := by decide +kernel

private theorem ok_root_3_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_10.r suffix10454 = some suffix11353 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_11.r T5_10.r suffix10455 = some suffix11353
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
            · exact ok_root_3_11_10_b3_b0
            · exact ok_root_3_11_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
            · exact ok_root_3_11_10_b3_b2
            · exact ok_root_3_11_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
            · exact ok_root_3_11_10_b3_b4
            · exact ok_root_3_11_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
            · exact ok_root_3_11_10_b3_b6
            · exact ok_root_3_11_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10730)
            · exact ok_root_3_11_10_b3_b8
            · exact ok_root_3_11_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10796)
            · exact ok_root_3_11_10_b3_b10
            · exact ok_root_3_11_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_3_11_10_b3_b12
            · exact ok_root_3_11_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10910)
            · exact ok_root_3_11_10_b3_b14
            · exact ok_root_3_11_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
            · exact ok_root_3_11_10_b3_b16
            · exact ok_root_3_11_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11036)
            · exact ok_root_3_11_10_b3_b18
            · exact ok_root_3_11_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11074)
            · exact ok_root_3_11_10_b3_b20
            · exact ok_root_3_11_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11086)
            · exact ok_root_3_11_10_b3_b22
            · exact ok_root_3_11_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
            · exact ok_root_3_11_10_b3_b24
            · exact ok_root_3_11_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_3_11_10_b3_b26
            · exact ok_root_3_11_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11264)
            · exact ok_root_3_11_10_b3_b28
            · exact ok_root_3_11_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
            · exact ok_root_3_11_10_b3_b30
            · exact ok_root_3_11_10_b3_b31

private theorem ok_root_3_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.l suffix11353 = some suffix11353 := by decide +kernel

private theorem ok_root_3_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.r suffix11353 = some suffix11354 := by decide +kernel

private theorem ok_root_3_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.l suffix11354 = some suffix11355 := by decide +kernel

private theorem ok_root_3_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.r suffix11355 = some suffix11392 := by decide +kernel

private theorem ok_root_3_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.l suffix11392 = some suffix11393 := by decide +kernel

private theorem ok_root_3_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.r suffix11393 = some suffix11402 := by decide +kernel

private theorem ok_root_3_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.l suffix11402 = some suffix11411 := by decide +kernel

private theorem ok_root_3_11_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix11412 = some suffix11413 := by decide +kernel

private theorem ok_root_3_11_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix11413 = some suffix11414 := by decide +kernel

private theorem ok_root_3_11_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix11414 = some suffix11437 := by decide +kernel

private theorem ok_root_3_11_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix11437 = some suffix11470 := by decide +kernel

private theorem ok_root_3_11_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix11470 = some suffix11471 := by decide +kernel

private theorem ok_root_3_11_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix11471 = some suffix11472 := by decide +kernel

private theorem ok_root_3_11_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix11472 = some suffix11496 := by decide +kernel

private theorem ok_root_3_11_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix11496 = some suffix11529 := by decide +kernel

private theorem ok_root_3_11_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix11529 = some suffix11529 := by decide +kernel

private theorem ok_root_3_11_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix11529 = some suffix11530 := by decide +kernel

private theorem ok_root_3_11_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix11530 = some suffix11531 := by decide +kernel

private theorem ok_root_3_11_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix11531 = some suffix11532 := by decide +kernel

private theorem ok_root_3_11_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix11532 = some suffix11532 := by decide +kernel

private theorem ok_root_3_11_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix11532 = some suffix11533 := by decide +kernel

private theorem ok_root_3_11_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix11533 = some suffix11534 := by decide +kernel

private theorem ok_root_3_11_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11534 = some suffix11535 := by decide +kernel

private theorem ok_root_3_11_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix11535 = some suffix11554 := by decide +kernel

private theorem ok_root_3_11_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix11554 = some suffix11579 := by decide +kernel

private theorem ok_root_3_11_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix11579 = some suffix11606 := by decide +kernel

private theorem ok_root_3_11_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix11606 = some suffix11639 := by decide +kernel

private theorem ok_root_3_11_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix11639 = some suffix11640 := by decide +kernel

private theorem ok_root_3_11_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix11640 = some suffix11657 := by decide +kernel

private theorem ok_root_3_11_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix11657 = some suffix11686 := by decide +kernel

private theorem ok_root_3_11_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix11686 = some suffix11719 := by decide +kernel

private theorem ok_root_3_11_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix11719 = some suffix11720 := by decide +kernel

private theorem ok_root_3_11_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix11720 = some suffix11721 := by decide +kernel

private theorem ok_root_3_11_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix11721 = some suffix11722 := by decide +kernel

private theorem ok_root_3_11_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix11722 = some suffix11723 := by decide +kernel

private theorem ok_root_3_11_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix11723 = some suffix11724 := by decide +kernel

private theorem ok_root_3_11_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix11724 = some suffix11725 := by decide +kernel

private theorem ok_root_3_11_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix11725 = some suffix11726 := by decide +kernel

private theorem ok_root_3_11_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11726 = some suffix11727 := by decide +kernel

private theorem ok_root_3_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.r suffix11411 = some suffix11727 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.r suffix11412 = some suffix11727
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11535)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
            · exact ok_root_3_11_10_b11_b0
            · exact ok_root_3_11_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
            · exact ok_root_3_11_10_b11_b2
            · exact ok_root_3_11_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
            · exact ok_root_3_11_10_b11_b4
            · exact ok_root_3_11_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
            · exact ok_root_3_11_10_b11_b6
            · exact ok_root_3_11_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
            · exact ok_root_3_11_10_b11_b8
            · exact ok_root_3_11_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
            · exact ok_root_3_11_10_b11_b10
            · exact ok_root_3_11_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
            · exact ok_root_3_11_10_b11_b12
            · exact ok_root_3_11_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11534)
            · exact ok_root_3_11_10_b11_b14
            · exact ok_root_3_11_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_3_11_10_b11_b16
            · exact ok_root_3_11_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
            · exact ok_root_3_11_10_b11_b18
            · exact ok_root_3_11_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_3_11_10_b11_b20
            · exact ok_root_3_11_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11686)
            · exact ok_root_3_11_10_b11_b22
            · exact ok_root_3_11_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
            · exact ok_root_3_11_10_b11_b24
            · exact ok_root_3_11_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11722)
            · exact ok_root_3_11_10_b11_b26
            · exact ok_root_3_11_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
            · exact ok_root_3_11_10_b11_b28
            · exact ok_root_3_11_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11726)
            · exact ok_root_3_11_10_b11_b30
            · exact ok_root_3_11_10_b11_b31

private theorem ok_root_3_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.l suffix11727 = some suffix11727 := by decide +kernel

private theorem ok_root_3_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.r suffix11727 = some suffix11728 := by decide +kernel

private theorem ok_root_3_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.l suffix11728 = some suffix11729 := by decide +kernel

private theorem ok_root_3_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.r suffix11729 = some suffix11771 := by decide +kernel

private theorem ok_root_3_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.l suffix11771 = some suffix11772 := by decide +kernel

private theorem ok_root_3_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.r suffix11772 = some suffix11777 := by decide +kernel

private theorem ok_root_3_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.l suffix11777 = some suffix11783 := by decide +kernel

private theorem ok_root_3_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.r suffix11783 = some suffix11860 := by decide +kernel

private theorem ok_root_3_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.l suffix11860 = some suffix11860 := by decide +kernel

private theorem ok_root_3_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.r suffix11860 = some suffix11860 := by decide +kernel

private theorem ok_root_3_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.l suffix11860 = some suffix11860 := by decide +kernel

private theorem ok_root_3_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.r suffix11860 = some suffix11862 := by decide +kernel

private theorem ok_root_3_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.l suffix11862 = some suffix11863 := by decide +kernel

private theorem ok_root_3_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.r suffix11863 = some suffix11866 := by decide +kernel

private theorem ok_root_3_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.l suffix11866 = some suffix11867 := by decide +kernel

private theorem ok_root_3_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.r suffix11867 = some suffix11952 := by decide +kernel

private theorem ok_root_3_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.l suffix11952 = some suffix11952 := by decide +kernel

private theorem ok_root_3_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.r suffix11952 = some suffix11953 := by decide +kernel

private theorem ok_root_3_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.l suffix11953 = some suffix11954 := by decide +kernel

private theorem ok_root_3_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.r suffix11954 = some suffix11965 := by decide +kernel

private theorem ok_root_3_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_11.v).add T5_10.v) T1_3 T2_8 T3_3 T4_11 T5_10 suffix10199 = some suffix11965 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_11 T5_10 suffix10200 = some suffix11965
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11771)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
            · exact ok_root_3_11_10_b0
            · exact ok_root_3_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10454)
            · exact ok_root_3_11_10_b2
            · exact ok_root_3_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11353)
            · exact ok_root_3_11_10_b4
            · exact ok_root_3_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11355)
            · exact ok_root_3_11_10_b6
            · exact ok_root_3_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11393)
            · exact ok_root_3_11_10_b8
            · exact ok_root_3_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11411)
            · exact ok_root_3_11_10_b10
            · exact ok_root_3_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11727)
            · exact ok_root_3_11_10_b12
            · exact ok_root_3_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11729)
            · exact ok_root_3_11_10_b14
            · exact ok_root_3_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11772)
            · exact ok_root_3_11_10_b16
            · exact ok_root_3_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11783)
            · exact ok_root_3_11_10_b18
            · exact ok_root_3_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_3_11_10_b20
            · exact ok_root_3_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_3_11_10_b22
            · exact ok_root_3_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11863)
            · exact ok_root_3_11_10_b24
            · exact ok_root_3_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11867)
            · exact ok_root_3_11_10_b26
            · exact ok_root_3_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11952)
            · exact ok_root_3_11_10_b28
            · exact ok_root_3_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11954)
            · exact ok_root_3_11_10_b30
            · exact ok_root_3_11_10_b31

private theorem ok_root_3_11_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.l suffix11966 = some suffix11971 := by decide +kernel

private theorem ok_root_3_11_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.l T5_11.r suffix11971 = some suffix11971 := by decide +kernel

private theorem ok_root_3_11_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l suffix11972 = some suffix12005 := by decide +kernel

private theorem ok_root_3_11_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r suffix12005 = some suffix12006 := by decide +kernel

private theorem ok_root_3_11_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l suffix12006 = some suffix12039 := by decide +kernel

private theorem ok_root_3_11_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r suffix12039 = some suffix12040 := by decide +kernel

private theorem ok_root_3_11_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l suffix12040 = some suffix12041 := by decide +kernel

private theorem ok_root_3_11_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r suffix12041 = some suffix12042 := by decide +kernel

private theorem ok_root_3_11_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l suffix12042 = some suffix12075 := by decide +kernel

private theorem ok_root_3_11_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r suffix12075 = some suffix12076 := by decide +kernel

private theorem ok_root_3_11_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l suffix12076 = some suffix12105 := by decide +kernel

private theorem ok_root_3_11_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r suffix12105 = some suffix12106 := by decide +kernel

private theorem ok_root_3_11_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l suffix12106 = some suffix12139 := by decide +kernel

private theorem ok_root_3_11_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r suffix12139 = some suffix12140 := by decide +kernel

private theorem ok_root_3_11_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l suffix12140 = some suffix12141 := by decide +kernel

private theorem ok_root_3_11_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r suffix12141 = some suffix12142 := by decide +kernel

private theorem ok_root_3_11_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l suffix12142 = some suffix12175 := by decide +kernel

private theorem ok_root_3_11_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r suffix12175 = some suffix12176 := by decide +kernel

private theorem ok_root_3_11_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.l suffix12176 = some suffix12177 := by decide +kernel

private theorem ok_root_3_11_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.l T5_11.l.r suffix12177 = some suffix12178 := by decide +kernel

private theorem ok_root_3_11_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.l suffix12178 = some suffix12211 := by decide +kernel

private theorem ok_root_3_11_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.l T4_11.r.r T5_11.l.r suffix12211 = some suffix12212 := by decide +kernel

private theorem ok_root_3_11_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.l suffix12212 = some suffix12213 := by decide +kernel

private theorem ok_root_3_11_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.l T5_11.l.r suffix12213 = some suffix12213 := by decide +kernel

private theorem ok_root_3_11_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.l suffix12213 = some suffix12244 := by decide +kernel

private theorem ok_root_3_11_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.l T3_3.l.r T4_11.r.r T5_11.l.r suffix12244 = some suffix12245 := by decide +kernel

private theorem ok_root_3_11_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.l suffix12245 = some suffix12246 := by decide +kernel

private theorem ok_root_3_11_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.l T5_11.l.r suffix12246 = some suffix12247 := by decide +kernel

private theorem ok_root_3_11_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.l suffix12247 = some suffix12280 := by decide +kernel

private theorem ok_root_3_11_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.l T4_11.r.r T5_11.l.r suffix12280 = some suffix12281 := by decide +kernel

private theorem ok_root_3_11_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.l suffix12281 = some suffix12282 := by decide +kernel

private theorem ok_root_3_11_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.l T5_11.l.r suffix12282 = some suffix12283 := by decide +kernel

private theorem ok_root_3_11_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.l.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.l suffix12283 = some suffix12316 := by decide +kernel

private theorem ok_root_3_11_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_11.l.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_11.l.r suffix12316 = some suffix12317 := by decide +kernel

private theorem ok_root_3_11_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.l suffix11971 = some suffix12317 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.l suffix11972 = some suffix12317
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12176)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12040)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12005)
            · exact ok_root_3_11_11_b2_b0
            · exact ok_root_3_11_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12039)
            · exact ok_root_3_11_11_b2_b2
            · exact ok_root_3_11_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12041)
            · exact ok_root_3_11_11_b2_b4
            · exact ok_root_3_11_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12075)
            · exact ok_root_3_11_11_b2_b6
            · exact ok_root_3_11_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12105)
            · exact ok_root_3_11_11_b2_b8
            · exact ok_root_3_11_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12139)
            · exact ok_root_3_11_11_b2_b10
            · exact ok_root_3_11_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12141)
            · exact ok_root_3_11_11_b2_b12
            · exact ok_root_3_11_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12175)
            · exact ok_root_3_11_11_b2_b14
            · exact ok_root_3_11_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12245)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12177)
            · exact ok_root_3_11_11_b2_b16
            · exact ok_root_3_11_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12211)
            · exact ok_root_3_11_11_b2_b18
            · exact ok_root_3_11_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_3_11_11_b2_b20
            · exact ok_root_3_11_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12244)
            · exact ok_root_3_11_11_b2_b22
            · exact ok_root_3_11_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12246)
            · exact ok_root_3_11_11_b2_b24
            · exact ok_root_3_11_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12280)
            · exact ok_root_3_11_11_b2_b26
            · exact ok_root_3_11_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12282)
            · exact ok_root_3_11_11_b2_b28
            · exact ok_root_3_11_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12316)
            · exact ok_root_3_11_11_b2_b30
            · exact ok_root_3_11_11_b2_b31

private theorem ok_root_3_11_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_11.r suffix12317 = some suffix12318 := by decide +kernel

private theorem ok_root_3_11_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.l suffix12318 = some suffix12318 := by decide +kernel

private theorem ok_root_3_11_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_11.r suffix12318 = some suffix12318 := by decide +kernel

private theorem ok_root_3_11_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.l suffix12318 = some suffix12331 := by decide +kernel

private theorem ok_root_3_11_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_11.r suffix12331 = some suffix12332 := by decide +kernel

private theorem ok_root_3_11_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.l suffix12332 = some suffix12333 := by decide +kernel

private theorem ok_root_3_11_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_11.r suffix12333 = some suffix12333 := by decide +kernel

private theorem ok_root_3_11_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.l suffix12333 = some suffix12448 := by decide +kernel

private theorem ok_root_3_11_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_11.r suffix12448 = some suffix12449 := by decide +kernel

private theorem ok_root_3_11_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.l suffix12449 = some suffix12450 := by decide +kernel

private theorem ok_root_3_11_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_11.r suffix12450 = some suffix12450 := by decide +kernel

private theorem ok_root_3_11_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.l suffix12450 = some suffix12463 := by decide +kernel

private theorem ok_root_3_11_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_11.r suffix12463 = some suffix12464 := by decide +kernel

private theorem ok_root_3_11_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.l suffix12464 = some suffix12465 := by decide +kernel

private theorem ok_root_3_11_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_11.r suffix12465 = some suffix12465 := by decide +kernel

private theorem ok_root_3_11_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.l suffix12465 = some suffix12481 := by decide +kernel

private theorem ok_root_3_11_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_11.r suffix12481 = some suffix12482 := by decide +kernel

private theorem ok_root_3_11_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.l suffix12482 = some suffix12482 := by decide +kernel

private theorem ok_root_3_11_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_11.r suffix12482 = some suffix12482 := by decide +kernel

private theorem ok_root_3_11_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.l suffix12482 = some suffix12485 := by decide +kernel

private theorem ok_root_3_11_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_11.r suffix12485 = some suffix12485 := by decide +kernel

private theorem ok_root_3_11_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.l suffix12485 = some suffix12486 := by decide +kernel

private theorem ok_root_3_11_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_11.r suffix12486 = some suffix12486 := by decide +kernel

private theorem ok_root_3_11_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.l suffix12486 = some suffix12503 := by decide +kernel

private theorem ok_root_3_11_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_11.r suffix12503 = some suffix12504 := by decide +kernel

private theorem ok_root_3_11_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.l suffix12504 = some suffix12504 := by decide +kernel

private theorem ok_root_3_11_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_11.r suffix12504 = some suffix12504 := by decide +kernel

private theorem ok_root_3_11_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.l suffix12504 = some suffix12512 := by decide +kernel

private theorem ok_root_3_11_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_11.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_11.r suffix12512 = some suffix12513 := by decide +kernel

private theorem ok_root_3_11_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_11.v).add T5_11.v) T1_3 T2_8 T3_3 T4_11 T5_11 suffix11965 = some suffix12513 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_11 T5_11 suffix11966 = some suffix12513
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12332)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11971)
            · exact ok_root_3_11_11_b0
            · exact ok_root_3_11_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12317)
            · exact ok_root_3_11_11_b2
            · exact ok_root_3_11_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
            · exact ok_root_3_11_11_b4
            · exact ok_root_3_11_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12331)
            · exact ok_root_3_11_11_b6
            · exact ok_root_3_11_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12333)
            · exact ok_root_3_11_11_b8
            · exact ok_root_3_11_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12448)
            · exact ok_root_3_11_11_b10
            · exact ok_root_3_11_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12450)
            · exact ok_root_3_11_11_b12
            · exact ok_root_3_11_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12463)
            · exact ok_root_3_11_11_b14
            · exact ok_root_3_11_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12465)
            · exact ok_root_3_11_11_b16
            · exact ok_root_3_11_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12481)
            · exact ok_root_3_11_11_b18
            · exact ok_root_3_11_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
            · exact ok_root_3_11_11_b20
            · exact ok_root_3_11_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12485)
            · exact ok_root_3_11_11_b22
            · exact ok_root_3_11_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12486)
            · exact ok_root_3_11_11_b24
            · exact ok_root_3_11_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_3_11_11_b26
            · exact ok_root_3_11_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
            · exact ok_root_3_11_11_b28
            · exact ok_root_3_11_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12512)
            · exact ok_root_3_11_11_b30
            · exact ok_root_3_11_11_b31

private theorem ok_root_3_11 : run_root_3 T4_11 suffix10195 = some suffix12513 := by
  have h12 : allH [] run_root_3_11 suffix12513 = some suffix12513 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

private theorem ok_root_3 : run_root T3_3 suffix2876 = some suffix12513 := by
  have h12 : allH [] run_root_3 suffix12513 = some suffix12513 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12513 = some suffix12729 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12729 = some suffix12753 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12753 = some suffix12766 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12766 = some suffix12777 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12777 = some suffix12784 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12784 = some suffix12799 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12799 = some suffix12836 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12836 = some suffix12849 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_8.v) T1_3 T2_8 L3 L4 L5 suffix0 = some suffix12849 := by
  have h12 : allH [] run_root suffix12849 = some suffix12849 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_8 L3 L4 L5 hs_3_8 = true := by
  rw [Replay03_08.original]
  exact Replay03_08.checked
#print axioms sub2_3_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
