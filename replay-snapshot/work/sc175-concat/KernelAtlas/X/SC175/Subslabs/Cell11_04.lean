import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_4.v).add v.v) T1_11 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add v.v) T1_11 T2_4 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix51 := by decide +kernel

private noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add v.v) T1_11 T2_4 T3_1 T4_1 v

private theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_3 : run_root_1_1 T5_3 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix51 = some suffix54 := by decide +kernel

private theorem ok_root_1_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.l suffix55 = some suffix59 := by decide +kernel

private theorem ok_root_1_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.r suffix59 = some suffix60 := by decide +kernel

private theorem ok_root_1_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.l suffix60 = some suffix181 := by decide +kernel

private theorem ok_root_1_1_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix182 = some suffix183 := by decide +kernel

private theorem ok_root_1_1_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix183 = some suffix184 := by decide +kernel

private theorem ok_root_1_1_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix184 = some suffix185 := by decide +kernel

private theorem ok_root_1_1_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix185 = some suffix186 := by decide +kernel

private theorem ok_root_1_1_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix186 = some suffix187 := by decide +kernel

private theorem ok_root_1_1_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix187 = some suffix188 := by decide +kernel

private theorem ok_root_1_1_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix188 = some suffix221 := by decide +kernel

private theorem ok_root_1_1_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix221 = some suffix254 := by decide +kernel

private theorem ok_root_1_1_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix254 = some suffix255 := by decide +kernel

private theorem ok_root_1_1_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix255 = some suffix256 := by decide +kernel

private theorem ok_root_1_1_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix256 = some suffix257 := by decide +kernel

private theorem ok_root_1_1_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix257 = some suffix258 := by decide +kernel

private theorem ok_root_1_1_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix258 = some suffix285 := by decide +kernel

private theorem ok_root_1_1_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix285 = some suffix315 := by decide +kernel

private theorem ok_root_1_1_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix315 = some suffix348 := by decide +kernel

private theorem ok_root_1_1_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix348 = some suffix381 := by decide +kernel

private theorem ok_root_1_1_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix381 = some suffix382 := by decide +kernel

private theorem ok_root_1_1_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix382 = some suffix383 := by decide +kernel

private theorem ok_root_1_1_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix383 = some suffix384 := by decide +kernel

private theorem ok_root_1_1_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix384 = some suffix385 := by decide +kernel

private theorem ok_root_1_1_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix385 = some suffix386 := by decide +kernel

private theorem ok_root_1_1_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix386 = some suffix409 := by decide +kernel

private theorem ok_root_1_1_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix409 = some suffix442 := by decide +kernel

private theorem ok_root_1_1_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix442 = some suffix474 := by decide +kernel

private theorem ok_root_1_1_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix474 = some suffix475 := by decide +kernel

private theorem ok_root_1_1_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_1_1_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix476 = some suffix477 := by decide +kernel

private theorem ok_root_1_1_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix477 = some suffix478 := by decide +kernel

private theorem ok_root_1_1_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix478 = some suffix500 := by decide +kernel

private theorem ok_root_1_1_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_1_1_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix501 = some suffix534 := by decide +kernel

private theorem ok_root_1_1_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix534 = some suffix567 := by decide +kernel

private theorem ok_root_1_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.r suffix181 = some suffix567 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.r suffix182 = some suffix567
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix183)
            · exact ok_root_1_1_8_b3_b0
            · exact ok_root_1_1_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix185)
            · exact ok_root_1_1_8_b3_b2
            · exact ok_root_1_1_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
            · exact ok_root_1_1_8_b3_b4
            · exact ok_root_1_1_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
            · exact ok_root_1_1_8_b3_b6
            · exact ok_root_1_1_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_1_1_8_b3_b8
            · exact ok_root_1_1_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
            · exact ok_root_1_1_8_b3_b10
            · exact ok_root_1_1_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_1_1_8_b3_b12
            · exact ok_root_1_1_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_1_1_8_b3_b14
            · exact ok_root_1_1_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_1_1_8_b3_b16
            · exact ok_root_1_1_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_1_1_8_b3_b18
            · exact ok_root_1_1_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
            · exact ok_root_1_1_8_b3_b20
            · exact ok_root_1_1_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_1_1_8_b3_b22
            · exact ok_root_1_1_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_1_1_8_b3_b24
            · exact ok_root_1_1_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_1_1_8_b3_b26
            · exact ok_root_1_1_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_1_1_8_b3_b28
            · exact ok_root_1_1_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix534)
            · exact ok_root_1_1_8_b3_b30
            · exact ok_root_1_1_8_b3_b31

private theorem ok_root_1_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.l suffix567 = some suffix569 := by decide +kernel

private theorem ok_root_1_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.r suffix569 = some suffix574 := by decide +kernel

private theorem ok_root_1_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.l suffix574 = some suffix683 := by decide +kernel

private theorem ok_root_1_1_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l suffix684 = some suffix709 := by decide +kernel

private theorem ok_root_1_1_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r suffix709 = some suffix710 := by decide +kernel

private theorem ok_root_1_1_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l suffix710 = some suffix743 := by decide +kernel

private theorem ok_root_1_1_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r suffix743 = some suffix774 := by decide +kernel

private theorem ok_root_1_1_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l suffix774 = some suffix775 := by decide +kernel

private theorem ok_root_1_1_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r suffix775 = some suffix776 := by decide +kernel

private theorem ok_root_1_1_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l suffix776 = some suffix797 := by decide +kernel

private theorem ok_root_1_1_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r suffix797 = some suffix798 := by decide +kernel

private theorem ok_root_1_1_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l suffix798 = some suffix813 := by decide +kernel

private theorem ok_root_1_1_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r suffix813 = some suffix834 := by decide +kernel

private theorem ok_root_1_1_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l suffix834 = some suffix867 := by decide +kernel

private theorem ok_root_1_1_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r suffix867 = some suffix900 := by decide +kernel

private theorem ok_root_1_1_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_1_1_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_1_1_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l suffix902 = some suffix926 := by decide +kernel

private theorem ok_root_1_1_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r suffix926 = some suffix952 := by decide +kernel

private theorem ok_root_1_1_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l suffix952 = some suffix953 := by decide +kernel

private theorem ok_root_1_1_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r suffix953 = some suffix954 := by decide +kernel

private theorem ok_root_1_1_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l suffix954 = some suffix987 := by decide +kernel

private theorem ok_root_1_1_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r suffix987 = some suffix1020 := by decide +kernel

private theorem ok_root_1_1_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l suffix1020 = some suffix1021 := by decide +kernel

private theorem ok_root_1_1_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r suffix1021 = some suffix1022 := by decide +kernel

private theorem ok_root_1_1_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l suffix1022 = some suffix1043 := by decide +kernel

private theorem ok_root_1_1_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r suffix1043 = some suffix1044 := by decide +kernel

private theorem ok_root_1_1_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l suffix1044 = some suffix1060 := by decide +kernel

private theorem ok_root_1_1_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r suffix1060 = some suffix1061 := by decide +kernel

private theorem ok_root_1_1_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l suffix1061 = some suffix1094 := by decide +kernel

private theorem ok_root_1_1_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r suffix1094 = some suffix1127 := by decide +kernel

private theorem ok_root_1_1_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l suffix1127 = some suffix1128 := by decide +kernel

private theorem ok_root_1_1_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r suffix1128 = some suffix1129 := by decide +kernel

private theorem ok_root_1_1_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l suffix1129 = some suffix1155 := by decide +kernel

private theorem ok_root_1_1_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r suffix1155 = some suffix1188 := by decide +kernel

private theorem ok_root_1_1_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.r suffix683 = some suffix1188 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.r suffix684 = some suffix1188
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_1_1_8_b7_b0
            · exact ok_root_1_1_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
            · exact ok_root_1_1_8_b7_b2
            · exact ok_root_1_1_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
            · exact ok_root_1_1_8_b7_b4
            · exact ok_root_1_1_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
            · exact ok_root_1_1_8_b7_b6
            · exact ok_root_1_1_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_1_1_8_b7_b8
            · exact ok_root_1_1_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
            · exact ok_root_1_1_8_b7_b10
            · exact ok_root_1_1_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_1_1_8_b7_b12
            · exact ok_root_1_1_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_1_1_8_b7_b14
            · exact ok_root_1_1_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_1_1_8_b7_b16
            · exact ok_root_1_1_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
            · exact ok_root_1_1_8_b7_b18
            · exact ok_root_1_1_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_1_1_8_b7_b20
            · exact ok_root_1_1_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_1_1_8_b7_b22
            · exact ok_root_1_1_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1127)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_1_1_8_b7_b24
            · exact ok_root_1_1_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1094)
            · exact ok_root_1_1_8_b7_b26
            · exact ok_root_1_1_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
            · exact ok_root_1_1_8_b7_b28
            · exact ok_root_1_1_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_1_1_8_b7_b30
            · exact ok_root_1_1_8_b7_b31

private theorem ok_root_1_1_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.l suffix1188 = some suffix1188 := by decide +kernel

private theorem ok_root_1_1_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_8.r suffix1188 = some suffix1189 := by decide +kernel

private theorem ok_root_1_1_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.l suffix1189 = some suffix1193 := by decide +kernel

private theorem ok_root_1_1_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_8.r suffix1193 = some suffix1350 := by decide +kernel

private theorem ok_root_1_1_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.l suffix1350 = some suffix1350 := by decide +kernel

private theorem ok_root_1_1_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_8.r suffix1350 = some suffix1351 := by decide +kernel

private theorem ok_root_1_1_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.l suffix1351 = some suffix1354 := by decide +kernel

private theorem ok_root_1_1_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_8.r suffix1354 = some suffix1567 := by decide +kernel

private theorem ok_root_1_1_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.l suffix1567 = some suffix1568 := by decide +kernel

private theorem ok_root_1_1_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_8.r suffix1568 = some suffix1569 := by decide +kernel

private theorem ok_root_1_1_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.l suffix1569 = some suffix1573 := by decide +kernel

private theorem ok_root_1_1_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_8.r suffix1573 = some suffix1665 := by decide +kernel

private theorem ok_root_1_1_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.l suffix1665 = some suffix1666 := by decide +kernel

private theorem ok_root_1_1_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_8.r suffix1666 = some suffix1667 := by decide +kernel

private theorem ok_root_1_1_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.l suffix1667 = some suffix1673 := by decide +kernel

private theorem ok_root_1_1_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_8.r suffix1673 = some suffix1800 := by decide +kernel

private theorem ok_root_1_1_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.l suffix1800 = some suffix1800 := by decide +kernel

private theorem ok_root_1_1_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_8.r suffix1800 = some suffix1801 := by decide +kernel

private theorem ok_root_1_1_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.l suffix1801 = some suffix1801 := by decide +kernel

private theorem ok_root_1_1_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_8.r suffix1801 = some suffix1835 := by decide +kernel

private theorem ok_root_1_1_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.l suffix1835 = some suffix1835 := by decide +kernel

private theorem ok_root_1_1_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_8.r suffix1835 = some suffix1836 := by decide +kernel

private theorem ok_root_1_1_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.l suffix1836 = some suffix1837 := by decide +kernel

private theorem ok_root_1_1_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_8.r suffix1837 = some suffix1880 := by decide +kernel

private theorem ok_root_1_1_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_8.v) T1_11 T2_4 T3_1 T4_1 T5_8 suffix54 = some suffix1880 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_1 T5_8 suffix55 = some suffix1880
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1567)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_1_1_8_b0
            · exact ok_root_1_1_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
            · exact ok_root_1_1_8_b2
            · exact ok_root_1_1_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_1_1_8_b4
            · exact ok_root_1_1_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_1_1_8_b6
            · exact ok_root_1_1_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_1_1_8_b8
            · exact ok_root_1_1_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_1_1_8_b10
            · exact ok_root_1_1_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_1_1_8_b12
            · exact ok_root_1_1_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1354)
            · exact ok_root_1_1_8_b14
            · exact ok_root_1_1_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
            · exact ok_root_1_1_8_b16
            · exact ok_root_1_1_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_1_1_8_b18
            · exact ok_root_1_1_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_1_1_8_b20
            · exact ok_root_1_1_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_1_1_8_b22
            · exact ok_root_1_1_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1800)
            · exact ok_root_1_1_8_b24
            · exact ok_root_1_1_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1801)
            · exact ok_root_1_1_8_b26
            · exact ok_root_1_1_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_1_8_b28
            · exact ok_root_1_1_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_1_1_8_b30
            · exact ok_root_1_1_8_b31

private theorem ok_root_1_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.l suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_1_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_9.r suffix1882 = some suffix1882 := by decide +kernel

private theorem ok_root_1_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.l suffix1882 = some suffix1967 := by decide +kernel

private theorem ok_root_1_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_9.r suffix1967 = some suffix1968 := by decide +kernel

private theorem ok_root_1_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.l suffix1968 = some suffix1969 := by decide +kernel

private theorem ok_root_1_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_9.r suffix1969 = some suffix1969 := by decide +kernel

private theorem ok_root_1_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.l suffix1969 = some suffix2069 := by decide +kernel

private theorem ok_root_1_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_9.r suffix2069 = some suffix2069 := by decide +kernel

private theorem ok_root_1_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.l suffix2069 = some suffix2070 := by decide +kernel

private theorem ok_root_1_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.l T5_9.r suffix2070 = some suffix2070 := by decide +kernel

private theorem ok_root_1_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.l suffix2070 = some suffix2211 := by decide +kernel

private theorem ok_root_1_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_1.r T5_9.r suffix2211 = some suffix2212 := by decide +kernel

private theorem ok_root_1_1_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.l suffix2212 = some suffix2213 := by decide +kernel

private theorem ok_root_1_1_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.l T5_9.r suffix2213 = some suffix2213 := by decide +kernel

private theorem ok_root_1_1_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.l suffix2213 = some suffix2418 := by decide +kernel

private theorem ok_root_1_1_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_1.r T5_9.r suffix2418 = some suffix2421 := by decide +kernel

private theorem ok_root_1_1_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.l suffix2421 = some suffix2422 := by decide +kernel

private theorem ok_root_1_1_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.l T5_9.r suffix2422 = some suffix2422 := by decide +kernel

private theorem ok_root_1_1_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.l suffix2422 = some suffix2459 := by decide +kernel

private theorem ok_root_1_1_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_1.r T5_9.r suffix2459 = some suffix2460 := by decide +kernel

private theorem ok_root_1_1_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.l suffix2460 = some suffix2461 := by decide +kernel

private theorem ok_root_1_1_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.l T5_9.r suffix2461 = some suffix2461 := by decide +kernel

private theorem ok_root_1_1_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.l suffix2461 = some suffix2508 := by decide +kernel

private theorem ok_root_1_1_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_1.r T5_9.r suffix2508 = some suffix2509 := by decide +kernel

private theorem ok_root_1_1_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.l suffix2509 = some suffix2510 := by decide +kernel

private theorem ok_root_1_1_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.l T5_9.r suffix2510 = some suffix2510 := by decide +kernel

private theorem ok_root_1_1_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.l suffix2510 = some suffix2581 := by decide +kernel

private theorem ok_root_1_1_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_1.r T5_9.r suffix2581 = some suffix2585 := by decide +kernel

private theorem ok_root_1_1_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.l suffix2585 = some suffix2586 := by decide +kernel

private theorem ok_root_1_1_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.l T5_9.r suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_1_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.l suffix2586 = some suffix2713 := by decide +kernel

private theorem ok_root_1_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_1.r T5_9.r suffix2713 = some suffix2720 := by decide +kernel

private theorem ok_root_1_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_9.v) T1_11 T2_4 T3_1 T4_1 T5_9 suffix1880 = some suffix2720 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_1 T5_9 suffix1881 = some suffix2720
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_1_1_9_b0
            · exact ok_root_1_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
            · exact ok_root_1_1_9_b2
            · exact ok_root_1_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_1_1_9_b4
            · exact ok_root_1_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_1_1_9_b6
            · exact ok_root_1_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
            · exact ok_root_1_1_9_b8
            · exact ok_root_1_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_1_1_9_b10
            · exact ok_root_1_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
            · exact ok_root_1_1_9_b12
            · exact ok_root_1_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
            · exact ok_root_1_1_9_b14
            · exact ok_root_1_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2422)
            · exact ok_root_1_1_9_b16
            · exact ok_root_1_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
            · exact ok_root_1_1_9_b18
            · exact ok_root_1_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
            · exact ok_root_1_1_9_b20
            · exact ok_root_1_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_1_1_9_b22
            · exact ok_root_1_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_1_1_9_b24
            · exact ok_root_1_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_1_1_9_b26
            · exact ok_root_1_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_1_1_9_b28
            · exact ok_root_1_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
            · exact ok_root_1_1_9_b30
            · exact ok_root_1_1_9_b31

private theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix2720 = some suffix2721 := by decide +kernel

private theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix51 = some suffix2721 := by
  have h12 : allH [] run_root_1_1 suffix2721 = some suffix2721 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

private noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_2.v).add v.v) T1_11 T2_4 T3_1 T4_2 v

private theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix2721 = some suffix2721 := by decide +kernel

private theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix2721 = some suffix2724 := by decide +kernel

private theorem ok_root_1_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.l suffix2725 = some suffix2862 := by decide +kernel

private theorem ok_root_1_2_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_1_2_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_1_2_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix2865 = some suffix2866 := by decide +kernel

private theorem ok_root_1_2_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix2866 = some suffix2867 := by decide +kernel

private theorem ok_root_1_2_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix2867 = some suffix2900 := by decide +kernel

private theorem ok_root_1_2_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix2900 = some suffix2933 := by decide +kernel

private theorem ok_root_1_2_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix2933 = some suffix2965 := by decide +kernel

private theorem ok_root_1_2_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix2965 = some suffix2998 := by decide +kernel

private theorem ok_root_1_2_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix2998 = some suffix2999 := by decide +kernel

private theorem ok_root_1_2_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix2999 = some suffix3000 := by decide +kernel

private theorem ok_root_1_2_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix3000 = some suffix3001 := by decide +kernel

private theorem ok_root_1_2_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix3001 = some suffix3002 := by decide +kernel

private theorem ok_root_1_2_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix3002 = some suffix3035 := by decide +kernel

private theorem ok_root_1_2_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix3035 = some suffix3068 := by decide +kernel

private theorem ok_root_1_2_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix3068 = some suffix3101 := by decide +kernel

private theorem ok_root_1_2_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix3101 = some suffix3134 := by decide +kernel

private theorem ok_root_1_2_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix3134 = some suffix3135 := by decide +kernel

private theorem ok_root_1_2_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix3135 = some suffix3136 := by decide +kernel

private theorem ok_root_1_2_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix3136 = some suffix3137 := by decide +kernel

private theorem ok_root_1_2_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix3137 = some suffix3138 := by decide +kernel

private theorem ok_root_1_2_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix3138 = some suffix3168 := by decide +kernel

private theorem ok_root_1_2_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix3168 = some suffix3201 := by decide +kernel

private theorem ok_root_1_2_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix3201 = some suffix3218 := by decide +kernel

private theorem ok_root_1_2_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix3218 = some suffix3244 := by decide +kernel

private theorem ok_root_1_2_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix3244 = some suffix3245 := by decide +kernel

private theorem ok_root_1_2_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix3245 = some suffix3246 := by decide +kernel

private theorem ok_root_1_2_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix3246 = some suffix3247 := by decide +kernel

private theorem ok_root_1_2_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix3247 = some suffix3248 := by decide +kernel

private theorem ok_root_1_2_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix3248 = some suffix3281 := by decide +kernel

private theorem ok_root_1_2_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix3281 = some suffix3314 := by decide +kernel

private theorem ok_root_1_2_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix3314 = some suffix3344 := by decide +kernel

private theorem ok_root_1_2_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix3344 = some suffix3377 := by decide +kernel

private theorem ok_root_1_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.r suffix2862 = some suffix3377 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.r suffix2863 = some suffix3377
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_1_2_8_b1_b0
            · exact ok_root_1_2_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
            · exact ok_root_1_2_8_b1_b2
            · exact ok_root_1_2_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_1_2_8_b1_b4
            · exact ok_root_1_2_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_1_2_8_b1_b6
            · exact ok_root_1_2_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_1_2_8_b1_b8
            · exact ok_root_1_2_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
            · exact ok_root_1_2_8_b1_b10
            · exact ok_root_1_2_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_1_2_8_b1_b12
            · exact ok_root_1_2_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
            · exact ok_root_1_2_8_b1_b14
            · exact ok_root_1_2_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_1_2_8_b1_b16
            · exact ok_root_1_2_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
            · exact ok_root_1_2_8_b1_b18
            · exact ok_root_1_2_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
            · exact ok_root_1_2_8_b1_b20
            · exact ok_root_1_2_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
            · exact ok_root_1_2_8_b1_b22
            · exact ok_root_1_2_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_1_2_8_b1_b24
            · exact ok_root_1_2_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_1_2_8_b1_b26
            · exact ok_root_1_2_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_1_2_8_b1_b28
            · exact ok_root_1_2_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3344)
            · exact ok_root_1_2_8_b1_b30
            · exact ok_root_1_2_8_b1_b31

private theorem ok_root_1_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.l suffix3377 = some suffix3380 := by decide +kernel

private theorem ok_root_1_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.r suffix3380 = some suffix3513 := by decide +kernel

private theorem ok_root_1_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_8.l suffix3513 = some suffix3746 := by decide +kernel

private theorem ok_root_1_2_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix3747 = some suffix3780 := by decide +kernel

private theorem ok_root_1_2_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_1_2_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix3813 = some suffix3846 := by decide +kernel

private theorem ok_root_1_2_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix3846 = some suffix3879 := by decide +kernel

private theorem ok_root_1_2_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix3879 = some suffix3907 := by decide +kernel

private theorem ok_root_1_2_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix3907 = some suffix3908 := by decide +kernel

private theorem ok_root_1_2_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix3908 = some suffix3927 := by decide +kernel

private theorem ok_root_1_2_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix3927 = some suffix3948 := by decide +kernel

private theorem ok_root_1_2_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix3948 = some suffix3981 := by decide +kernel

private theorem ok_root_1_2_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix3981 = some suffix4014 := by decide +kernel

private theorem ok_root_1_2_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix4014 = some suffix4047 := by decide +kernel

private theorem ok_root_1_2_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix4047 = some suffix4080 := by decide +kernel

private theorem ok_root_1_2_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix4080 = some suffix4113 := by decide +kernel

private theorem ok_root_1_2_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix4113 = some suffix4146 := by decide +kernel

private theorem ok_root_1_2_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix4146 = some suffix4179 := by decide +kernel

private theorem ok_root_1_2_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix4179 = some suffix4212 := by decide +kernel

private theorem ok_root_1_2_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix4212 = some suffix4245 := by decide +kernel

private theorem ok_root_1_2_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix4245 = some suffix4278 := by decide +kernel

private theorem ok_root_1_2_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix4278 = some suffix4304 := by decide +kernel

private theorem ok_root_1_2_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix4304 = some suffix4333 := by decide +kernel

private theorem ok_root_1_2_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix4333 = some suffix4360 := by decide +kernel

private theorem ok_root_1_2_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix4360 = some suffix4386 := by decide +kernel

private theorem ok_root_1_2_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix4386 = some suffix4394 := by decide +kernel

private theorem ok_root_1_2_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix4394 = some suffix4411 := by decide +kernel

private theorem ok_root_1_2_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix4411 = some suffix4444 := by decide +kernel

private theorem ok_root_1_2_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix4444 = some suffix4477 := by decide +kernel

private theorem ok_root_1_2_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix4477 = some suffix4510 := by decide +kernel

private theorem ok_root_1_2_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix4510 = some suffix4543 := by decide +kernel

private theorem ok_root_1_2_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix4543 = some suffix4576 := by decide +kernel

private theorem ok_root_1_2_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix4576 = some suffix4609 := by decide +kernel

private theorem ok_root_1_2_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix4609 = some suffix4639 := by decide +kernel

private theorem ok_root_1_2_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix4639 = some suffix4672 := by decide +kernel

private theorem ok_root_1_2_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_8.r suffix3746 = some suffix4672 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.r T4_2.l T5_8.r suffix3747 = some suffix4672
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4212)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3879)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
            · exact ok_root_1_2_8_b5_b0
            · exact ok_root_1_2_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
            · exact ok_root_1_2_8_b5_b2
            · exact ok_root_1_2_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
            · exact ok_root_1_2_8_b5_b4
            · exact ok_root_1_2_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
            · exact ok_root_1_2_8_b5_b6
            · exact ok_root_1_2_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_1_2_8_b5_b8
            · exact ok_root_1_2_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_1_2_8_b5_b10
            · exact ok_root_1_2_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
            · exact ok_root_1_2_8_b5_b12
            · exact ok_root_1_2_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
            · exact ok_root_1_2_8_b5_b14
            · exact ok_root_1_2_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_1_2_8_b5_b16
            · exact ok_root_1_2_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4304)
            · exact ok_root_1_2_8_b5_b18
            · exact ok_root_1_2_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4360)
            · exact ok_root_1_2_8_b5_b20
            · exact ok_root_1_2_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4394)
            · exact ok_root_1_2_8_b5_b22
            · exact ok_root_1_2_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4444)
            · exact ok_root_1_2_8_b5_b24
            · exact ok_root_1_2_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_1_2_8_b5_b26
            · exact ok_root_1_2_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
            · exact ok_root_1_2_8_b5_b28
            · exact ok_root_1_2_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
            · exact ok_root_1_2_8_b5_b30
            · exact ok_root_1_2_8_b5_b31

private theorem ok_root_1_2_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_8.l suffix4672 = some suffix4678 := by decide +kernel

private theorem ok_root_1_2_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_8.r suffix4678 = some suffix4917 := by decide +kernel

private theorem ok_root_1_2_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_2.l T5_8.l suffix4917 = some suffix4924 := by decide +kernel

private theorem ok_root_1_2_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_8.r.l suffix4925 = some suffix4926 := by decide +kernel

private theorem ok_root_1_2_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_8.r.r suffix4926 = some suffix4927 := by decide +kernel

private theorem ok_root_1_2_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_8.r.l suffix4927 = some suffix4928 := by decide +kernel

private theorem ok_root_1_2_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_8.r.r suffix4928 = some suffix4929 := by decide +kernel

private theorem ok_root_1_2_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_8.r.l suffix4929 = some suffix4962 := by decide +kernel

private theorem ok_root_1_2_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_8.r.r suffix4962 = some suffix4995 := by decide +kernel

private theorem ok_root_1_2_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_8.r.l suffix4995 = some suffix5028 := by decide +kernel

private theorem ok_root_1_2_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_8.r.r suffix5028 = some suffix5061 := by decide +kernel

private theorem ok_root_1_2_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_8.r.l suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_1_2_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_8.r.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_1_2_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_8.r.l suffix5063 = some suffix5064 := by decide +kernel

private theorem ok_root_1_2_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_8.r.r suffix5064 = some suffix5065 := by decide +kernel

private theorem ok_root_1_2_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_8.r.l suffix5065 = some suffix5066 := by decide +kernel

private theorem ok_root_1_2_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_8.r.r suffix5066 = some suffix5097 := by decide +kernel

private theorem ok_root_1_2_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_8.r.l suffix5097 = some suffix5098 := by decide +kernel

private theorem ok_root_1_2_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_8.r.r suffix5098 = some suffix5131 := by decide +kernel

private theorem ok_root_1_2_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_8.r.l suffix5131 = some suffix5132 := by decide +kernel

private theorem ok_root_1_2_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_8.r.r suffix5132 = some suffix5133 := by decide +kernel

private theorem ok_root_1_2_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_8.r.l suffix5133 = some suffix5134 := by decide +kernel

private theorem ok_root_1_2_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_8.r.r suffix5134 = some suffix5135 := by decide +kernel

private theorem ok_root_1_2_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_8.r.l suffix5135 = some suffix5166 := by decide +kernel

private theorem ok_root_1_2_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_8.r.r suffix5166 = some suffix5199 := by decide +kernel

private theorem ok_root_1_2_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_8.r.l suffix5199 = some suffix5227 := by decide +kernel

private theorem ok_root_1_2_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_8.r.r suffix5227 = some suffix5260 := by decide +kernel

private theorem ok_root_1_2_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.l T5_8.r.l suffix5260 = some suffix5260 := by decide +kernel

private theorem ok_root_1_2_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.l T5_8.r.r suffix5260 = some suffix5261 := by decide +kernel

private theorem ok_root_1_2_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.r T5_8.r.l suffix5261 = some suffix5261 := by decide +kernel

private theorem ok_root_1_2_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.r T5_8.r.r suffix5261 = some suffix5262 := by decide +kernel

private theorem ok_root_1_2_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.l T5_8.r.l suffix5262 = some suffix5263 := by decide +kernel

private theorem ok_root_1_2_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.l T5_8.r.r suffix5263 = some suffix5293 := by decide +kernel

private theorem ok_root_1_2_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.r T5_8.r.l suffix5293 = some suffix5294 := by decide +kernel

private theorem ok_root_1_2_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.r T5_8.r.r suffix5294 = some suffix5325 := by decide +kernel

private theorem ok_root_1_2_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_2.l T5_8.r suffix4924 = some suffix5325 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.l T4_2.l T5_8.r suffix4925 = some suffix5325
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4926)
            · exact ok_root_1_2_8_b9_b0
            · exact ok_root_1_2_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4928)
            · exact ok_root_1_2_8_b9_b2
            · exact ok_root_1_2_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
            · exact ok_root_1_2_8_b9_b4
            · exact ok_root_1_2_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5028)
            · exact ok_root_1_2_8_b9_b6
            · exact ok_root_1_2_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_1_2_8_b9_b8
            · exact ok_root_1_2_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5064)
            · exact ok_root_1_2_8_b9_b10
            · exact ok_root_1_2_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
            · exact ok_root_1_2_8_b9_b12
            · exact ok_root_1_2_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
            · exact ok_root_1_2_8_b9_b14
            · exact ok_root_1_2_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5132)
            · exact ok_root_1_2_8_b9_b16
            · exact ok_root_1_2_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
            · exact ok_root_1_2_8_b9_b18
            · exact ok_root_1_2_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5166)
            · exact ok_root_1_2_8_b9_b20
            · exact ok_root_1_2_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
            · exact ok_root_1_2_8_b9_b22
            · exact ok_root_1_2_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_1_2_8_b9_b24
            · exact ok_root_1_2_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5261)
            · exact ok_root_1_2_8_b9_b26
            · exact ok_root_1_2_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5263)
            · exact ok_root_1_2_8_b9_b28
            · exact ok_root_1_2_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5294)
            · exact ok_root_1_2_8_b9_b30
            · exact ok_root_1_2_8_b9_b31

private theorem ok_root_1_2_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.l T4_2.r T5_8.l suffix5325 = some suffix5326 := by decide +kernel

private theorem ok_root_1_2_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.l T4_2.r T5_8.r suffix5326 = some suffix5484 := by decide +kernel

private theorem ok_root_1_2_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_2.l T5_8.l suffix5484 = some suffix5493 := by decide +kernel

private theorem ok_root_1_2_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.l suffix5494 = some suffix5527 := by decide +kernel

private theorem ok_root_1_2_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.r suffix5527 = some suffix5560 := by decide +kernel

private theorem ok_root_1_2_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.l suffix5560 = some suffix5593 := by decide +kernel

private theorem ok_root_1_2_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.r suffix5593 = some suffix5626 := by decide +kernel

private theorem ok_root_1_2_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.l suffix5626 = some suffix5627 := by decide +kernel

private theorem ok_root_1_2_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.r suffix5627 = some suffix5660 := by decide +kernel

private theorem ok_root_1_2_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.l suffix5660 = some suffix5661 := by decide +kernel

private theorem ok_root_1_2_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.r suffix5661 = some suffix5694 := by decide +kernel

private theorem ok_root_1_2_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.l suffix5694 = some suffix5695 := by decide +kernel

private theorem ok_root_1_2_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.r suffix5695 = some suffix5727 := by decide +kernel

private theorem ok_root_1_2_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.l suffix5727 = some suffix5728 := by decide +kernel

private theorem ok_root_1_2_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.r suffix5728 = some suffix5761 := by decide +kernel

private theorem ok_root_1_2_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.l suffix5761 = some suffix5762 := by decide +kernel

private theorem ok_root_1_2_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.r suffix5762 = some suffix5763 := by decide +kernel

private theorem ok_root_1_2_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.l suffix5763 = some suffix5764 := by decide +kernel

private theorem ok_root_1_2_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.r suffix5764 = some suffix5765 := by decide +kernel

private theorem ok_root_1_2_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.l suffix5765 = some suffix5798 := by decide +kernel

private theorem ok_root_1_2_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.r suffix5798 = some suffix5831 := by decide +kernel

private theorem ok_root_1_2_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.l suffix5831 = some suffix5864 := by decide +kernel

private theorem ok_root_1_2_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.r suffix5864 = some suffix5897 := by decide +kernel

private theorem ok_root_1_2_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.l suffix5897 = some suffix5925 := by decide +kernel

private theorem ok_root_1_2_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.r suffix5925 = some suffix5958 := by decide +kernel

private theorem ok_root_1_2_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.l suffix5958 = some suffix5988 := by decide +kernel

private theorem ok_root_1_2_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.r suffix5988 = some suffix6021 := by decide +kernel

private theorem ok_root_1_2_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.l suffix6021 = some suffix6022 := by decide +kernel

private theorem ok_root_1_2_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.r suffix6022 = some suffix6055 := by decide +kernel

private theorem ok_root_1_2_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.l suffix6055 = some suffix6056 := by decide +kernel

private theorem ok_root_1_2_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.r suffix6056 = some suffix6089 := by decide +kernel

private theorem ok_root_1_2_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.l suffix6089 = some suffix6090 := by decide +kernel

private theorem ok_root_1_2_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.r suffix6090 = some suffix6091 := by decide +kernel

private theorem ok_root_1_2_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.l suffix6091 = some suffix6092 := by decide +kernel

private theorem ok_root_1_2_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.r suffix6092 = some suffix6093 := by decide +kernel

private theorem ok_root_1_2_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_2.l T5_8.r suffix5493 = some suffix6093 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.r T4_2.l T5_8.r suffix5494 = some suffix6093
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5765)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5694)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5560)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5527)
            · exact ok_root_1_2_8_b13_b0
            · exact ok_root_1_2_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5593)
            · exact ok_root_1_2_8_b13_b2
            · exact ok_root_1_2_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5627)
            · exact ok_root_1_2_8_b13_b4
            · exact ok_root_1_2_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5661)
            · exact ok_root_1_2_8_b13_b6
            · exact ok_root_1_2_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5695)
            · exact ok_root_1_2_8_b13_b8
            · exact ok_root_1_2_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5728)
            · exact ok_root_1_2_8_b13_b10
            · exact ok_root_1_2_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5762)
            · exact ok_root_1_2_8_b13_b12
            · exact ok_root_1_2_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5764)
            · exact ok_root_1_2_8_b13_b14
            · exact ok_root_1_2_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5798)
            · exact ok_root_1_2_8_b13_b16
            · exact ok_root_1_2_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5864)
            · exact ok_root_1_2_8_b13_b18
            · exact ok_root_1_2_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_1_2_8_b13_b20
            · exact ok_root_1_2_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5988)
            · exact ok_root_1_2_8_b13_b22
            · exact ok_root_1_2_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_1_2_8_b13_b24
            · exact ok_root_1_2_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6056)
            · exact ok_root_1_2_8_b13_b26
            · exact ok_root_1_2_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6090)
            · exact ok_root_1_2_8_b13_b28
            · exact ok_root_1_2_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6092)
            · exact ok_root_1_2_8_b13_b30
            · exact ok_root_1_2_8_b13_b31

private theorem ok_root_1_2_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.r T3_1.r T4_2.r T5_8.l suffix6093 = some suffix6098 := by decide +kernel

private theorem ok_root_1_2_8_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.l T5_8.r.l suffix6099 = some suffix6128 := by decide +kernel

private theorem ok_root_1_2_8_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.l T5_8.r.r suffix6128 = some suffix6161 := by decide +kernel

private theorem ok_root_1_2_8_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.r T5_8.r.l suffix6161 = some suffix6162 := by decide +kernel

private theorem ok_root_1_2_8_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.r T5_8.r.r suffix6162 = some suffix6186 := by decide +kernel

private theorem ok_root_1_2_8_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.l T5_8.r.l suffix6186 = some suffix6187 := by decide +kernel

private theorem ok_root_1_2_8_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.l T5_8.r.r suffix6187 = some suffix6219 := by decide +kernel

private theorem ok_root_1_2_8_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.r T5_8.r.l suffix6219 = some suffix6220 := by decide +kernel

private theorem ok_root_1_2_8_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.r T5_8.r.r suffix6220 = some suffix6221 := by decide +kernel

private theorem ok_root_1_2_8_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.l T5_8.r.l suffix6221 = some suffix6222 := by decide +kernel

private theorem ok_root_1_2_8_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.l T5_8.r.r suffix6222 = some suffix6249 := by decide +kernel

private theorem ok_root_1_2_8_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.r T5_8.r.l suffix6249 = some suffix6250 := by decide +kernel

private theorem ok_root_1_2_8_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.r T5_8.r.r suffix6250 = some suffix6251 := by decide +kernel

private theorem ok_root_1_2_8_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.l T5_8.r.l suffix6251 = some suffix6252 := by decide +kernel

private theorem ok_root_1_2_8_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.l T5_8.r.r suffix6252 = some suffix6253 := by decide +kernel

private theorem ok_root_1_2_8_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.r T5_8.r.l suffix6253 = some suffix6253 := by decide +kernel

private theorem ok_root_1_2_8_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.r T5_8.r.r suffix6253 = some suffix6254 := by decide +kernel

private theorem ok_root_1_2_8_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.l T5_8.r.l suffix6254 = some suffix6277 := by decide +kernel

private theorem ok_root_1_2_8_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.l T5_8.r.r suffix6277 = some suffix6310 := by decide +kernel

private theorem ok_root_1_2_8_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.r T5_8.r.l suffix6310 = some suffix6311 := by decide +kernel

private theorem ok_root_1_2_8_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.r T5_8.r.r suffix6311 = some suffix6332 := by decide +kernel

private theorem ok_root_1_2_8_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.l T5_8.r.l suffix6332 = some suffix6333 := by decide +kernel

private theorem ok_root_1_2_8_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.l T5_8.r.r suffix6333 = some suffix6366 := by decide +kernel

private theorem ok_root_1_2_8_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.r T5_8.r.l suffix6366 = some suffix6367 := by decide +kernel

private theorem ok_root_1_2_8_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.r T5_8.r.r suffix6367 = some suffix6380 := by decide +kernel

private theorem ok_root_1_2_8_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.l T5_8.r.l suffix6380 = some suffix6381 := by decide +kernel

private theorem ok_root_1_2_8_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.l T5_8.r.r suffix6381 = some suffix6414 := by decide +kernel

private theorem ok_root_1_2_8_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.r T5_8.r.l suffix6414 = some suffix6415 := by decide +kernel

private theorem ok_root_1_2_8_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.r T5_8.r.r suffix6415 = some suffix6416 := by decide +kernel

private theorem ok_root_1_2_8_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.l T5_8.r.l suffix6416 = some suffix6417 := by decide +kernel

private theorem ok_root_1_2_8_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.l T5_8.r.r suffix6417 = some suffix6418 := by decide +kernel

private theorem ok_root_1_2_8_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.r T5_8.r.l suffix6418 = some suffix6419 := by decide +kernel

private theorem ok_root_1_2_8_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.r T5_8.r.r suffix6419 = some suffix6420 := by decide +kernel

private theorem ok_root_1_2_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.r T3_1.r T4_2.r T5_8.r suffix6098 = some suffix6420 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.r T4_2.r T5_8.r suffix6099 = some suffix6420
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6254)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6128)
            · exact ok_root_1_2_8_b15_b0
            · exact ok_root_1_2_8_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6162)
            · exact ok_root_1_2_8_b15_b2
            · exact ok_root_1_2_8_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_1_2_8_b15_b4
            · exact ok_root_1_2_8_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6220)
            · exact ok_root_1_2_8_b15_b6
            · exact ok_root_1_2_8_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
            · exact ok_root_1_2_8_b15_b8
            · exact ok_root_1_2_8_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
            · exact ok_root_1_2_8_b15_b10
            · exact ok_root_1_2_8_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6252)
            · exact ok_root_1_2_8_b15_b12
            · exact ok_root_1_2_8_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6253)
            · exact ok_root_1_2_8_b15_b14
            · exact ok_root_1_2_8_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6277)
            · exact ok_root_1_2_8_b15_b16
            · exact ok_root_1_2_8_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_1_2_8_b15_b18
            · exact ok_root_1_2_8_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_1_2_8_b15_b20
            · exact ok_root_1_2_8_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6367)
            · exact ok_root_1_2_8_b15_b22
            · exact ok_root_1_2_8_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6381)
            · exact ok_root_1_2_8_b15_b24
            · exact ok_root_1_2_8_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6415)
            · exact ok_root_1_2_8_b15_b26
            · exact ok_root_1_2_8_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_1_2_8_b15_b28
            · exact ok_root_1_2_8_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
            · exact ok_root_1_2_8_b15_b30
            · exact ok_root_1_2_8_b15_b31

private theorem ok_root_1_2_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_2.l T5_8.l suffix6420 = some suffix6423 := by decide +kernel

private theorem ok_root_1_2_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_2.l T5_8.r suffix6423 = some suffix6552 := by decide +kernel

private theorem ok_root_1_2_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.l T4_2.r T5_8.l suffix6552 = some suffix6552 := by decide +kernel

private theorem ok_root_1_2_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.l T4_2.r T5_8.r suffix6552 = some suffix6561 := by decide +kernel

private theorem ok_root_1_2_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_2.l T5_8.l suffix6561 = some suffix6568 := by decide +kernel

private theorem ok_root_1_2_8_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix6569 = some suffix6588 := by decide +kernel

private theorem ok_root_1_2_8_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix6588 = some suffix6613 := by decide +kernel

private theorem ok_root_1_2_8_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix6613 = some suffix6614 := by decide +kernel

private theorem ok_root_1_2_8_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix6614 = some suffix6627 := by decide +kernel

private theorem ok_root_1_2_8_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix6627 = some suffix6634 := by decide +kernel

private theorem ok_root_1_2_8_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix6634 = some suffix6635 := by decide +kernel

private theorem ok_root_1_2_8_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix6635 = some suffix6637 := by decide +kernel

private theorem ok_root_1_2_8_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix6637 = some suffix6638 := by decide +kernel

private theorem ok_root_1_2_8_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix6638 = some suffix6663 := by decide +kernel

private theorem ok_root_1_2_8_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix6663 = some suffix6696 := by decide +kernel

private theorem ok_root_1_2_8_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix6696 = some suffix6717 := by decide +kernel

private theorem ok_root_1_2_8_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix6717 = some suffix6750 := by decide +kernel

private theorem ok_root_1_2_8_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix6750 = some suffix6771 := by decide +kernel

private theorem ok_root_1_2_8_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix6771 = some suffix6804 := by decide +kernel

private theorem ok_root_1_2_8_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix6804 = some suffix6819 := by decide +kernel

private theorem ok_root_1_2_8_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix6819 = some suffix6851 := by decide +kernel

private theorem ok_root_1_2_8_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix6851 = some suffix6852 := by decide +kernel

private theorem ok_root_1_2_8_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix6852 = some suffix6853 := by decide +kernel

private theorem ok_root_1_2_8_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix6853 = some suffix6853 := by decide +kernel

private theorem ok_root_1_2_8_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix6853 = some suffix6853 := by decide +kernel

private theorem ok_root_1_2_8_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix6853 = some suffix6853 := by decide +kernel

private theorem ok_root_1_2_8_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix6853 = some suffix6854 := by decide +kernel

private theorem ok_root_1_2_8_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix6854 = some suffix6854 := by decide +kernel

private theorem ok_root_1_2_8_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix6854 = some suffix6854 := by decide +kernel

private theorem ok_root_1_2_8_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix6854 = some suffix6855 := by decide +kernel

private theorem ok_root_1_2_8_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix6855 = some suffix6856 := by decide +kernel

private theorem ok_root_1_2_8_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix6856 = some suffix6857 := by decide +kernel

private theorem ok_root_1_2_8_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix6857 = some suffix6866 := by decide +kernel

private theorem ok_root_1_2_8_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_1_2_8_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_1_2_8_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix6868 = some suffix6869 := by decide +kernel

private theorem ok_root_1_2_8_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix6869 = some suffix6870 := by decide +kernel

private theorem ok_root_1_2_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_2.l T5_8.r suffix6568 = some suffix6870 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_4.l T3_1.r T4_2.l T5_8.r suffix6569 = some suffix6870
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6851)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6588)
            · exact ok_root_1_2_8_b21_b0
            · exact ok_root_1_2_8_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
            · exact ok_root_1_2_8_b21_b2
            · exact ok_root_1_2_8_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6634)
            · exact ok_root_1_2_8_b21_b4
            · exact ok_root_1_2_8_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6637)
            · exact ok_root_1_2_8_b21_b6
            · exact ok_root_1_2_8_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6663)
            · exact ok_root_1_2_8_b21_b8
            · exact ok_root_1_2_8_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
            · exact ok_root_1_2_8_b21_b10
            · exact ok_root_1_2_8_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
            · exact ok_root_1_2_8_b21_b12
            · exact ok_root_1_2_8_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
            · exact ok_root_1_2_8_b21_b14
            · exact ok_root_1_2_8_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6852)
            · exact ok_root_1_2_8_b21_b16
            · exact ok_root_1_2_8_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
            · exact ok_root_1_2_8_b21_b18
            · exact ok_root_1_2_8_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
            · exact ok_root_1_2_8_b21_b20
            · exact ok_root_1_2_8_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6854)
            · exact ok_root_1_2_8_b21_b22
            · exact ok_root_1_2_8_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
            · exact ok_root_1_2_8_b21_b24
            · exact ok_root_1_2_8_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
            · exact ok_root_1_2_8_b21_b26
            · exact ok_root_1_2_8_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_1_2_8_b21_b28
            · exact ok_root_1_2_8_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6869)
            · exact ok_root_1_2_8_b21_b30
            · exact ok_root_1_2_8_b21_b31

private theorem ok_root_1_2_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_11.r T2_4.l T3_1.r T4_2.r T5_8.l suffix6870 = some suffix6871 := by decide +kernel

private theorem ok_root_1_2_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_11.r T2_4.l T3_1.r T4_2.r T5_8.r suffix6871 = some suffix6908 := by decide +kernel

private theorem ok_root_1_2_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_2.l T5_8.l suffix6908 = some suffix6909 := by decide +kernel

private theorem ok_root_1_2_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_2.l T5_8.r suffix6909 = some suffix7039 := by decide +kernel

private theorem ok_root_1_2_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.l T4_2.r T5_8.l suffix7039 = some suffix7039 := by decide +kernel

private theorem ok_root_1_2_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.l T4_2.r T5_8.r suffix7039 = some suffix7060 := by decide +kernel

private theorem ok_root_1_2_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_2.l T5_8.l suffix7060 = some suffix7061 := by decide +kernel

private theorem ok_root_1_2_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.l suffix7062 = some suffix7082 := by decide +kernel

private theorem ok_root_1_2_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.r suffix7082 = some suffix7115 := by decide +kernel

private theorem ok_root_1_2_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.l suffix7115 = some suffix7134 := by decide +kernel

private theorem ok_root_1_2_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.r suffix7134 = some suffix7167 := by decide +kernel

private theorem ok_root_1_2_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.l suffix7167 = some suffix7168 := by decide +kernel

private theorem ok_root_1_2_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.r suffix7168 = some suffix7200 := by decide +kernel

private theorem ok_root_1_2_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.l suffix7200 = some suffix7201 := by decide +kernel

private theorem ok_root_1_2_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.r suffix7201 = some suffix7234 := by decide +kernel

private theorem ok_root_1_2_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.l suffix7234 = some suffix7235 := by decide +kernel

private theorem ok_root_1_2_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.r suffix7235 = some suffix7262 := by decide +kernel

private theorem ok_root_1_2_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.l suffix7262 = some suffix7263 := by decide +kernel

private theorem ok_root_1_2_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.r suffix7263 = some suffix7294 := by decide +kernel

private theorem ok_root_1_2_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.l suffix7294 = some suffix7295 := by decide +kernel

private theorem ok_root_1_2_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.r suffix7295 = some suffix7296 := by decide +kernel

private theorem ok_root_1_2_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.l suffix7296 = some suffix7297 := by decide +kernel

private theorem ok_root_1_2_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.r suffix7297 = some suffix7298 := by decide +kernel

private theorem ok_root_1_2_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.l suffix7298 = some suffix7299 := by decide +kernel

private theorem ok_root_1_2_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.l T5_8.r.r suffix7299 = some suffix7320 := by decide +kernel

private theorem ok_root_1_2_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.l suffix7320 = some suffix7321 := by decide +kernel

private theorem ok_root_1_2_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.r T5_8.r.r suffix7321 = some suffix7338 := by decide +kernel

private theorem ok_root_1_2_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.l suffix7338 = some suffix7339 := by decide +kernel

private theorem ok_root_1_2_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.l T5_8.r.r suffix7339 = some suffix7340 := by decide +kernel

private theorem ok_root_1_2_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.l suffix7340 = some suffix7341 := by decide +kernel

private theorem ok_root_1_2_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.r T5_8.r.r suffix7341 = some suffix7360 := by decide +kernel

private theorem ok_root_1_2_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.l suffix7360 = some suffix7360 := by decide +kernel

private theorem ok_root_1_2_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.l T5_8.r.r suffix7360 = some suffix7361 := by decide +kernel

private theorem ok_root_1_2_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.l suffix7361 = some suffix7361 := by decide +kernel

private theorem ok_root_1_2_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.r T5_8.r.r suffix7361 = some suffix7368 := by decide +kernel

private theorem ok_root_1_2_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.l suffix7368 = some suffix7368 := by decide +kernel

private theorem ok_root_1_2_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.l T5_8.r.r suffix7368 = some suffix7369 := by decide +kernel

private theorem ok_root_1_2_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.l suffix7369 = some suffix7369 := by decide +kernel

private theorem ok_root_1_2_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.r T5_8.r.r suffix7369 = some suffix7370 := by decide +kernel

private theorem ok_root_1_2_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_2.l T5_8.r suffix7061 = some suffix7370 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_4.r T3_1.r T4_2.l T5_8.r suffix7062 = some suffix7370
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7234)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7167)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7082)
            · exact ok_root_1_2_8_b29_b0
            · exact ok_root_1_2_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7134)
            · exact ok_root_1_2_8_b29_b2
            · exact ok_root_1_2_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7168)
            · exact ok_root_1_2_8_b29_b4
            · exact ok_root_1_2_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
            · exact ok_root_1_2_8_b29_b6
            · exact ok_root_1_2_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
            · exact ok_root_1_2_8_b29_b8
            · exact ok_root_1_2_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_1_2_8_b29_b10
            · exact ok_root_1_2_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7295)
            · exact ok_root_1_2_8_b29_b12
            · exact ok_root_1_2_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_1_2_8_b29_b14
            · exact ok_root_1_2_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_1_2_8_b29_b16
            · exact ok_root_1_2_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7321)
            · exact ok_root_1_2_8_b29_b18
            · exact ok_root_1_2_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
            · exact ok_root_1_2_8_b29_b20
            · exact ok_root_1_2_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7341)
            · exact ok_root_1_2_8_b29_b22
            · exact ok_root_1_2_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7360)
            · exact ok_root_1_2_8_b29_b24
            · exact ok_root_1_2_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7361)
            · exact ok_root_1_2_8_b29_b26
            · exact ok_root_1_2_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
            · exact ok_root_1_2_8_b29_b28
            · exact ok_root_1_2_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
            · exact ok_root_1_2_8_b29_b30
            · exact ok_root_1_2_8_b29_b31

private theorem ok_root_1_2_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.l.v) T1_11.r T2_4.r T3_1.r T4_2.r T5_8.l suffix7370 = some suffix7371 := by decide +kernel

private theorem ok_root_1_2_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_8.r.v) T1_11.r T2_4.r T3_1.r T4_2.r T5_8.r suffix7371 = some suffix7487 := by decide +kernel

private theorem ok_root_1_2_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_8.v) T1_11 T2_4 T3_1 T4_2 T5_8 suffix2724 = some suffix7487 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_2 T5_8 suffix2725 = some suffix7487
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6420)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_1_2_8_b0
            · exact ok_root_1_2_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3380)
            · exact ok_root_1_2_8_b2
            · exact ok_root_1_2_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
            · exact ok_root_1_2_8_b4
            · exact ok_root_1_2_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
            · exact ok_root_1_2_8_b6
            · exact ok_root_1_2_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4924)
            · exact ok_root_1_2_8_b8
            · exact ok_root_1_2_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_1_2_8_b10
            · exact ok_root_1_2_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
            · exact ok_root_1_2_8_b12
            · exact ok_root_1_2_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6098)
            · exact ok_root_1_2_8_b14
            · exact ok_root_1_2_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
            · exact ok_root_1_2_8_b16
            · exact ok_root_1_2_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
            · exact ok_root_1_2_8_b18
            · exact ok_root_1_2_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6568)
            · exact ok_root_1_2_8_b20
            · exact ok_root_1_2_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
            · exact ok_root_1_2_8_b22
            · exact ok_root_1_2_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6909)
            · exact ok_root_1_2_8_b24
            · exact ok_root_1_2_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
            · exact ok_root_1_2_8_b26
            · exact ok_root_1_2_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_1_2_8_b28
            · exact ok_root_1_2_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_1_2_8_b30
            · exact ok_root_1_2_8_b31

private theorem ok_root_1_2_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.l suffix7488 = some suffix7645 := by decide +kernel

private theorem ok_root_1_2_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_9.r suffix7645 = some suffix7646 := by decide +kernel

private theorem ok_root_1_2_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.l suffix7646 = some suffix7721 := by decide +kernel

private theorem ok_root_1_2_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_9.r suffix7721 = some suffix7722 := by decide +kernel

private theorem ok_root_1_2_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix7723 = some suffix7724 := by decide +kernel

private theorem ok_root_1_2_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix7724 = some suffix7725 := by decide +kernel

private theorem ok_root_1_2_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix7725 = some suffix7726 := by decide +kernel

private theorem ok_root_1_2_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix7726 = some suffix7727 := by decide +kernel

private theorem ok_root_1_2_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix7727 = some suffix7728 := by decide +kernel

private theorem ok_root_1_2_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix7728 = some suffix7728 := by decide +kernel

private theorem ok_root_1_2_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix7728 = some suffix7729 := by decide +kernel

private theorem ok_root_1_2_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix7729 = some suffix7729 := by decide +kernel

private theorem ok_root_1_2_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix7729 = some suffix7762 := by decide +kernel

private theorem ok_root_1_2_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix7762 = some suffix7763 := by decide +kernel

private theorem ok_root_1_2_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix7763 = some suffix7796 := by decide +kernel

private theorem ok_root_1_2_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix7796 = some suffix7797 := by decide +kernel

private theorem ok_root_1_2_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix7797 = some suffix7822 := by decide +kernel

private theorem ok_root_1_2_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix7822 = some suffix7823 := by decide +kernel

private theorem ok_root_1_2_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix7823 = some suffix7854 := by decide +kernel

private theorem ok_root_1_2_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix7854 = some suffix7855 := by decide +kernel

private theorem ok_root_1_2_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.l suffix7855 = some suffix7856 := by decide +kernel

private theorem ok_root_1_2_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_9.l.r suffix7856 = some suffix7857 := by decide +kernel

private theorem ok_root_1_2_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.l suffix7857 = some suffix7858 := by decide +kernel

private theorem ok_root_1_2_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.r T5_9.l.r suffix7858 = some suffix7859 := by decide +kernel

private theorem ok_root_1_2_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.l suffix7859 = some suffix7860 := by decide +kernel

private theorem ok_root_1_2_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.l T5_9.l.r suffix7860 = some suffix7860 := by decide +kernel

private theorem ok_root_1_2_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.l suffix7860 = some suffix7861 := by decide +kernel

private theorem ok_root_1_2_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_2.l.r T5_9.l.r suffix7861 = some suffix7861 := by decide +kernel

private theorem ok_root_1_2_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.l suffix7861 = some suffix7894 := by decide +kernel

private theorem ok_root_1_2_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.l T5_9.l.r suffix7894 = some suffix7895 := by decide +kernel

private theorem ok_root_1_2_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.l suffix7895 = some suffix7928 := by decide +kernel

private theorem ok_root_1_2_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_2.l.r T5_9.l.r suffix7928 = some suffix7929 := by decide +kernel

private theorem ok_root_1_2_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.l suffix7929 = some suffix7962 := by decide +kernel

private theorem ok_root_1_2_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.l T5_9.l.r suffix7962 = some suffix7963 := by decide +kernel

private theorem ok_root_1_2_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.l suffix7963 = some suffix7996 := by decide +kernel

private theorem ok_root_1_2_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.l.r T3_1.r.r T4_2.l.r T5_9.l.r suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_1_2_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.l suffix7722 = some suffix7997 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.l suffix7723 = some suffix7997
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_1_2_9_b4_b0
            · exact ok_root_1_2_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7726)
            · exact ok_root_1_2_9_b4_b2
            · exact ok_root_1_2_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7728)
            · exact ok_root_1_2_9_b4_b4
            · exact ok_root_1_2_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
            · exact ok_root_1_2_9_b4_b6
            · exact ok_root_1_2_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7797)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_1_2_9_b4_b8
            · exact ok_root_1_2_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
            · exact ok_root_1_2_9_b4_b10
            · exact ok_root_1_2_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_1_2_9_b4_b12
            · exact ok_root_1_2_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7854)
            · exact ok_root_1_2_9_b4_b14
            · exact ok_root_1_2_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7856)
            · exact ok_root_1_2_9_b4_b16
            · exact ok_root_1_2_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7858)
            · exact ok_root_1_2_9_b4_b18
            · exact ok_root_1_2_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7860)
            · exact ok_root_1_2_9_b4_b20
            · exact ok_root_1_2_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7861)
            · exact ok_root_1_2_9_b4_b22
            · exact ok_root_1_2_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7894)
            · exact ok_root_1_2_9_b4_b24
            · exact ok_root_1_2_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
            · exact ok_root_1_2_9_b4_b26
            · exact ok_root_1_2_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_1_2_9_b4_b28
            · exact ok_root_1_2_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_1_2_9_b4_b30
            · exact ok_root_1_2_9_b4_b31

private theorem ok_root_1_2_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_9.r suffix7997 = some suffix7998 := by decide +kernel

private theorem ok_root_1_2_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.l suffix7998 = some suffix8118 := by decide +kernel

private theorem ok_root_1_2_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.l T3_1.r T4_2.r T5_9.r suffix8118 = some suffix8119 := by decide +kernel

private theorem ok_root_1_2_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix8120 = some suffix8121 := by decide +kernel

private theorem ok_root_1_2_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix8121 = some suffix8122 := by decide +kernel

private theorem ok_root_1_2_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix8122 = some suffix8123 := by decide +kernel

private theorem ok_root_1_2_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix8123 = some suffix8124 := by decide +kernel

private theorem ok_root_1_2_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix8124 = some suffix8157 := by decide +kernel

private theorem ok_root_1_2_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix8157 = some suffix8185 := by decide +kernel

private theorem ok_root_1_2_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix8185 = some suffix8218 := by decide +kernel

private theorem ok_root_1_2_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r suffix8218 = some suffix8251 := by decide +kernel

private theorem ok_root_1_2_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l suffix8251 = some suffix8252 := by decide +kernel

private theorem ok_root_1_2_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r suffix8252 = some suffix8253 := by decide +kernel

private theorem ok_root_1_2_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l suffix8253 = some suffix8254 := by decide +kernel

private theorem ok_root_1_2_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r suffix8254 = some suffix8255 := by decide +kernel

private theorem ok_root_1_2_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l suffix8255 = some suffix8285 := by decide +kernel

private theorem ok_root_1_2_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r suffix8285 = some suffix8301 := by decide +kernel

private theorem ok_root_1_2_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l suffix8301 = some suffix8334 := by decide +kernel

private theorem ok_root_1_2_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r suffix8334 = some suffix8366 := by decide +kernel

private theorem ok_root_1_2_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix8366 = some suffix8367 := by decide +kernel

private theorem ok_root_1_2_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix8367 = some suffix8368 := by decide +kernel

private theorem ok_root_1_2_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_1_2_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix8369 = some suffix8370 := by decide +kernel

private theorem ok_root_1_2_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix8370 = some suffix8403 := by decide +kernel

private theorem ok_root_1_2_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix8403 = some suffix8436 := by decide +kernel

private theorem ok_root_1_2_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix8436 = some suffix8469 := by decide +kernel

private theorem ok_root_1_2_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r suffix8469 = some suffix8502 := by decide +kernel

private theorem ok_root_1_2_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l suffix8502 = some suffix8503 := by decide +kernel

private theorem ok_root_1_2_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r suffix8503 = some suffix8504 := by decide +kernel

private theorem ok_root_1_2_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_1_2_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r suffix8505 = some suffix8506 := by decide +kernel

private theorem ok_root_1_2_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l suffix8506 = some suffix8539 := by decide +kernel

private theorem ok_root_1_2_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r suffix8539 = some suffix8568 := by decide +kernel

private theorem ok_root_1_2_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l suffix8568 = some suffix8601 := by decide +kernel

private theorem ok_root_1_2_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r suffix8601 = some suffix8634 := by decide +kernel

private theorem ok_root_1_2_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_2.l T5_9.l suffix8119 = some suffix8634 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.l T4_2.l T5_9.l suffix8120 = some suffix8634
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
            · exact ok_root_1_2_9_b8_b0
            · exact ok_root_1_2_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
            · exact ok_root_1_2_9_b8_b2
            · exact ok_root_1_2_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_1_2_9_b8_b4
            · exact ok_root_1_2_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
            · exact ok_root_1_2_9_b8_b6
            · exact ok_root_1_2_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8252)
            · exact ok_root_1_2_9_b8_b8
            · exact ok_root_1_2_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
            · exact ok_root_1_2_9_b8_b10
            · exact ok_root_1_2_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8285)
            · exact ok_root_1_2_9_b8_b12
            · exact ok_root_1_2_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_1_2_9_b8_b14
            · exact ok_root_1_2_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
            · exact ok_root_1_2_9_b8_b16
            · exact ok_root_1_2_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
            · exact ok_root_1_2_9_b8_b18
            · exact ok_root_1_2_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_1_2_9_b8_b20
            · exact ok_root_1_2_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8469)
            · exact ok_root_1_2_9_b8_b22
            · exact ok_root_1_2_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
            · exact ok_root_1_2_9_b8_b24
            · exact ok_root_1_2_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
            · exact ok_root_1_2_9_b8_b26
            · exact ok_root_1_2_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8539)
            · exact ok_root_1_2_9_b8_b28
            · exact ok_root_1_2_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8601)
            · exact ok_root_1_2_9_b8_b30
            · exact ok_root_1_2_9_b8_b31

private theorem ok_root_1_2_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_2.l T5_9.r suffix8634 = some suffix8644 := by decide +kernel

private theorem ok_root_1_2_9_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.r.l T5_9.l.l suffix8645 = some suffix8646 := by decide +kernel

private theorem ok_root_1_2_9_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.r.l T5_9.l.r suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_1_2_9_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.r.r T5_9.l.l suffix8647 = some suffix8648 := by decide +kernel

private theorem ok_root_1_2_9_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.l T4_2.r.r T5_9.l.r suffix8648 = some suffix8649 := by decide +kernel

private theorem ok_root_1_2_9_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.r.l T5_9.l.l suffix8649 = some suffix8682 := by decide +kernel

private theorem ok_root_1_2_9_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.r.l T5_9.l.r suffix8682 = some suffix8713 := by decide +kernel

private theorem ok_root_1_2_9_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.r.r T5_9.l.l suffix8713 = some suffix8714 := by decide +kernel

private theorem ok_root_1_2_9_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.l.r T4_2.r.r T5_9.l.r suffix8714 = some suffix8715 := by decide +kernel

private theorem ok_root_1_2_9_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.r.l T5_9.l.l suffix8715 = some suffix8716 := by decide +kernel

private theorem ok_root_1_2_9_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.r.l T5_9.l.r suffix8716 = some suffix8717 := by decide +kernel

private theorem ok_root_1_2_9_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.r.r T5_9.l.l suffix8717 = some suffix8718 := by decide +kernel

private theorem ok_root_1_2_9_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.l T4_2.r.r T5_9.l.r suffix8718 = some suffix8719 := by decide +kernel

private theorem ok_root_1_2_9_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.r.l T5_9.l.l suffix8719 = some suffix8752 := by decide +kernel

private theorem ok_root_1_2_9_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.r.l T5_9.l.r suffix8752 = some suffix8784 := by decide +kernel

private theorem ok_root_1_2_9_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.r.r T5_9.l.l suffix8784 = some suffix8785 := by decide +kernel

private theorem ok_root_1_2_9_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.l.r T4_2.r.r T5_9.l.r suffix8785 = some suffix8786 := by decide +kernel

private theorem ok_root_1_2_9_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.r.l T5_9.l.l suffix8786 = some suffix8787 := by decide +kernel

private theorem ok_root_1_2_9_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.r.l T5_9.l.r suffix8787 = some suffix8788 := by decide +kernel

private theorem ok_root_1_2_9_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.r.r T5_9.l.l suffix8788 = some suffix8789 := by decide +kernel

private theorem ok_root_1_2_9_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.l T4_2.r.r T5_9.l.r suffix8789 = some suffix8789 := by decide +kernel

private theorem ok_root_1_2_9_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.r.l T5_9.l.l suffix8789 = some suffix8822 := by decide +kernel

private theorem ok_root_1_2_9_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.r.l T5_9.l.r suffix8822 = some suffix8852 := by decide +kernel

private theorem ok_root_1_2_9_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.r.r T5_9.l.l suffix8852 = some suffix8870 := by decide +kernel

private theorem ok_root_1_2_9_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.l.r T4_2.r.r T5_9.l.r suffix8870 = some suffix8871 := by decide +kernel

private theorem ok_root_1_2_9_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.r.l T5_9.l.l suffix8871 = some suffix8872 := by decide +kernel

private theorem ok_root_1_2_9_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.r.l T5_9.l.r suffix8872 = some suffix8873 := by decide +kernel

private theorem ok_root_1_2_9_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.r.r T5_9.l.l suffix8873 = some suffix8874 := by decide +kernel

private theorem ok_root_1_2_9_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.l T4_2.r.r T5_9.l.r suffix8874 = some suffix8875 := by decide +kernel

private theorem ok_root_1_2_9_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.r.l T5_9.l.l suffix8875 = some suffix8908 := by decide +kernel

private theorem ok_root_1_2_9_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.r.l T5_9.l.r suffix8908 = some suffix8941 := by decide +kernel

private theorem ok_root_1_2_9_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.r.r T5_9.l.l suffix8941 = some suffix8963 := by decide +kernel

private theorem ok_root_1_2_9_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.l.r T4_2.r.r T5_9.l.r suffix8963 = some suffix8964 := by decide +kernel

private theorem ok_root_1_2_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.l T4_2.r T5_9.l suffix8644 = some suffix8964 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.l T4_2.r T5_9.l suffix8645 = some suffix8964
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
            · exact ok_root_1_2_9_b10_b0
            · exact ok_root_1_2_9_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
            · exact ok_root_1_2_9_b10_b2
            · exact ok_root_1_2_9_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
            · exact ok_root_1_2_9_b10_b4
            · exact ok_root_1_2_9_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
            · exact ok_root_1_2_9_b10_b6
            · exact ok_root_1_2_9_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
            · exact ok_root_1_2_9_b10_b8
            · exact ok_root_1_2_9_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
            · exact ok_root_1_2_9_b10_b10
            · exact ok_root_1_2_9_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
            · exact ok_root_1_2_9_b10_b12
            · exact ok_root_1_2_9_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_1_2_9_b10_b14
            · exact ok_root_1_2_9_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8871)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
            · exact ok_root_1_2_9_b10_b16
            · exact ok_root_1_2_9_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8789)
            · exact ok_root_1_2_9_b10_b18
            · exact ok_root_1_2_9_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
            · exact ok_root_1_2_9_b10_b20
            · exact ok_root_1_2_9_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8870)
            · exact ok_root_1_2_9_b10_b22
            · exact ok_root_1_2_9_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8872)
            · exact ok_root_1_2_9_b10_b24
            · exact ok_root_1_2_9_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8874)
            · exact ok_root_1_2_9_b10_b26
            · exact ok_root_1_2_9_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_1_2_9_b10_b28
            · exact ok_root_1_2_9_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
            · exact ok_root_1_2_9_b10_b30
            · exact ok_root_1_2_9_b10_b31

private theorem ok_root_1_2_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.l T4_2.r T5_9.r suffix8964 = some suffix8974 := by decide +kernel

private theorem ok_root_1_2_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.l suffix8975 = some suffix9008 := by decide +kernel

private theorem ok_root_1_2_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.r suffix9008 = some suffix9036 := by decide +kernel

private theorem ok_root_1_2_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.l suffix9036 = some suffix9069 := by decide +kernel

private theorem ok_root_1_2_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.r suffix9069 = some suffix9102 := by decide +kernel

private theorem ok_root_1_2_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.l suffix9102 = some suffix9133 := by decide +kernel

private theorem ok_root_1_2_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.r suffix9133 = some suffix9134 := by decide +kernel

private theorem ok_root_1_2_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.l suffix9134 = some suffix9167 := by decide +kernel

private theorem ok_root_1_2_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.r suffix9167 = some suffix9191 := by decide +kernel

private theorem ok_root_1_2_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.l suffix9191 = some suffix9224 := by decide +kernel

private theorem ok_root_1_2_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.r suffix9224 = some suffix9248 := by decide +kernel

private theorem ok_root_1_2_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.l suffix9248 = some suffix9281 := by decide +kernel

private theorem ok_root_1_2_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.r suffix9281 = some suffix9314 := by decide +kernel

private theorem ok_root_1_2_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.l suffix9314 = some suffix9337 := by decide +kernel

private theorem ok_root_1_2_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.r suffix9337 = some suffix9347 := by decide +kernel

private theorem ok_root_1_2_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.l suffix9347 = some suffix9380 := by decide +kernel

private theorem ok_root_1_2_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.r suffix9380 = some suffix9400 := by decide +kernel

private theorem ok_root_1_2_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.l suffix9400 = some suffix9433 := by decide +kernel

private theorem ok_root_1_2_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.r suffix9433 = some suffix9466 := by decide +kernel

private theorem ok_root_1_2_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.l suffix9466 = some suffix9499 := by decide +kernel

private theorem ok_root_1_2_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.r suffix9499 = some suffix9532 := by decide +kernel

private theorem ok_root_1_2_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.l suffix9532 = some suffix9565 := by decide +kernel

private theorem ok_root_1_2_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.r suffix9565 = some suffix9594 := by decide +kernel

private theorem ok_root_1_2_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.l suffix9594 = some suffix9627 := by decide +kernel

private theorem ok_root_1_2_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.r suffix9627 = some suffix9660 := by decide +kernel

private theorem ok_root_1_2_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.l suffix9660 = some suffix9693 := by decide +kernel

private theorem ok_root_1_2_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.r suffix9693 = some suffix9726 := by decide +kernel

private theorem ok_root_1_2_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.l suffix9726 = some suffix9759 := by decide +kernel

private theorem ok_root_1_2_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.r suffix9759 = some suffix9792 := by decide +kernel

private theorem ok_root_1_2_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.l suffix9792 = some suffix9825 := by decide +kernel

private theorem ok_root_1_2_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.r suffix9825 = some suffix9854 := by decide +kernel

private theorem ok_root_1_2_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.l suffix9854 = some suffix9887 := by decide +kernel

private theorem ok_root_1_2_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.r suffix9887 = some suffix9920 := by decide +kernel

private theorem ok_root_1_2_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_2.l T5_9.l suffix8974 = some suffix9920 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.r T4_2.l T5_9.l suffix8975 = some suffix9920
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9400)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9191)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9008)
            · exact ok_root_1_2_9_b12_b0
            · exact ok_root_1_2_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9069)
            · exact ok_root_1_2_9_b12_b2
            · exact ok_root_1_2_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9133)
            · exact ok_root_1_2_9_b12_b4
            · exact ok_root_1_2_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9167)
            · exact ok_root_1_2_9_b12_b6
            · exact ok_root_1_2_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
            · exact ok_root_1_2_9_b12_b8
            · exact ok_root_1_2_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_1_2_9_b12_b10
            · exact ok_root_1_2_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9337)
            · exact ok_root_1_2_9_b12_b12
            · exact ok_root_1_2_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9380)
            · exact ok_root_1_2_9_b12_b14
            · exact ok_root_1_2_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9660)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9433)
            · exact ok_root_1_2_9_b12_b16
            · exact ok_root_1_2_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
            · exact ok_root_1_2_9_b12_b18
            · exact ok_root_1_2_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
            · exact ok_root_1_2_9_b12_b20
            · exact ok_root_1_2_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9627)
            · exact ok_root_1_2_9_b12_b22
            · exact ok_root_1_2_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9792)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9693)
            · exact ok_root_1_2_9_b12_b24
            · exact ok_root_1_2_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9759)
            · exact ok_root_1_2_9_b12_b26
            · exact ok_root_1_2_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9825)
            · exact ok_root_1_2_9_b12_b28
            · exact ok_root_1_2_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
            · exact ok_root_1_2_9_b12_b30
            · exact ok_root_1_2_9_b12_b31

private theorem ok_root_1_2_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_2.l T5_9.r suffix9920 = some suffix9999 := by decide +kernel

private theorem ok_root_1_2_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.l suffix10000 = some suffix10033 := by decide +kernel

private theorem ok_root_1_2_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.r suffix10033 = some suffix10066 := by decide +kernel

private theorem ok_root_1_2_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.l suffix10066 = some suffix10099 := by decide +kernel

private theorem ok_root_1_2_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.r suffix10099 = some suffix10100 := by decide +kernel

private theorem ok_root_1_2_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.l suffix10100 = some suffix10133 := by decide +kernel

private theorem ok_root_1_2_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.r suffix10133 = some suffix10157 := by decide +kernel

private theorem ok_root_1_2_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.l suffix10157 = some suffix10158 := by decide +kernel

private theorem ok_root_1_2_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.r suffix10158 = some suffix10159 := by decide +kernel

private theorem ok_root_1_2_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.l suffix10159 = some suffix10192 := by decide +kernel

private theorem ok_root_1_2_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.r suffix10192 = some suffix10225 := by decide +kernel

private theorem ok_root_1_2_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.l suffix10225 = some suffix10255 := by decide +kernel

private theorem ok_root_1_2_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.r suffix10255 = some suffix10256 := by decide +kernel

private theorem ok_root_1_2_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.l suffix10256 = some suffix10288 := by decide +kernel

private theorem ok_root_1_2_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.r suffix10288 = some suffix10316 := by decide +kernel

private theorem ok_root_1_2_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.l suffix10316 = some suffix10317 := by decide +kernel

private theorem ok_root_1_2_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.r suffix10317 = some suffix10318 := by decide +kernel

private theorem ok_root_1_2_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.l suffix10318 = some suffix10351 := by decide +kernel

private theorem ok_root_1_2_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.r suffix10351 = some suffix10384 := by decide +kernel

private theorem ok_root_1_2_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.l suffix10384 = some suffix10416 := by decide +kernel

private theorem ok_root_1_2_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.r suffix10416 = some suffix10442 := by decide +kernel

private theorem ok_root_1_2_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.l suffix10442 = some suffix10475 := by decide +kernel

private theorem ok_root_1_2_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.r suffix10475 = some suffix10508 := by decide +kernel

private theorem ok_root_1_2_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.l suffix10508 = some suffix10509 := by decide +kernel

private theorem ok_root_1_2_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.r suffix10509 = some suffix10510 := by decide +kernel

private theorem ok_root_1_2_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.l suffix10510 = some suffix10543 := by decide +kernel

private theorem ok_root_1_2_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.r suffix10543 = some suffix10576 := by decide +kernel

private theorem ok_root_1_2_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.l suffix10576 = some suffix10609 := by decide +kernel

private theorem ok_root_1_2_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.r suffix10609 = some suffix10642 := by decide +kernel

private theorem ok_root_1_2_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.l suffix10642 = some suffix10675 := by decide +kernel

private theorem ok_root_1_2_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.r suffix10675 = some suffix10708 := by decide +kernel

private theorem ok_root_1_2_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.l suffix10708 = some suffix10740 := by decide +kernel

private theorem ok_root_1_2_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.r suffix10740 = some suffix10773 := by decide +kernel

private theorem ok_root_1_2_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.l T2_4.r T3_1.r T4_2.r T5_9.l suffix9999 = some suffix10773 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.r T3_1.r T4_2.r T5_9.l suffix10000 = some suffix10773
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10318)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
            · exact ok_root_1_2_9_b14_b0
            · exact ok_root_1_2_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
            · exact ok_root_1_2_9_b14_b2
            · exact ok_root_1_2_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10133)
            · exact ok_root_1_2_9_b14_b4
            · exact ok_root_1_2_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10158)
            · exact ok_root_1_2_9_b14_b6
            · exact ok_root_1_2_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10192)
            · exact ok_root_1_2_9_b14_b8
            · exact ok_root_1_2_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10255)
            · exact ok_root_1_2_9_b14_b10
            · exact ok_root_1_2_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_1_2_9_b14_b12
            · exact ok_root_1_2_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10317)
            · exact ok_root_1_2_9_b14_b14
            · exact ok_root_1_2_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10510)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10442)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10351)
            · exact ok_root_1_2_9_b14_b16
            · exact ok_root_1_2_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10416)
            · exact ok_root_1_2_9_b14_b18
            · exact ok_root_1_2_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10475)
            · exact ok_root_1_2_9_b14_b20
            · exact ok_root_1_2_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10509)
            · exact ok_root_1_2_9_b14_b22
            · exact ok_root_1_2_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10543)
            · exact ok_root_1_2_9_b14_b24
            · exact ok_root_1_2_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_1_2_9_b14_b26
            · exact ok_root_1_2_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10675)
            · exact ok_root_1_2_9_b14_b28
            · exact ok_root_1_2_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10740)
            · exact ok_root_1_2_9_b14_b30
            · exact ok_root_1_2_9_b14_b31

private theorem ok_root_1_2_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.l T2_4.r T3_1.r T4_2.r T5_9.r suffix10773 = some suffix10875 := by decide +kernel

private theorem ok_root_1_2_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_2.l T5_9.l suffix10875 = some suffix10947 := by decide +kernel

private theorem ok_root_1_2_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_2.l T5_9.r suffix10947 = some suffix10948 := by decide +kernel

private theorem ok_root_1_2_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.l T4_2.r T5_9.l suffix10948 = some suffix10961 := by decide +kernel

private theorem ok_root_1_2_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.l T4_2.r T5_9.r suffix10961 = some suffix10961 := by decide +kernel

private theorem ok_root_1_2_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_2.l T5_9.l suffix10961 = some suffix11147 := by decide +kernel

private theorem ok_root_1_2_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_2.l T5_9.r suffix11147 = some suffix11148 := by decide +kernel

private theorem ok_root_1_2_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_4.l T3_1.r T4_2.r T5_9.l suffix11148 = some suffix11195 := by decide +kernel

private theorem ok_root_1_2_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.l.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_4.l T3_1.r T4_2.r T5_9.r suffix11195 = some suffix11196 := by decide +kernel

private theorem ok_root_1_2_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix11197 = some suffix11198 := by decide +kernel

private theorem ok_root_1_2_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix11198 = some suffix11199 := by decide +kernel

private theorem ok_root_1_2_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix11199 = some suffix11200 := by decide +kernel

private theorem ok_root_1_2_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix11200 = some suffix11201 := by decide +kernel

private theorem ok_root_1_2_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix11201 = some suffix11234 := by decide +kernel

private theorem ok_root_1_2_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix11234 = some suffix11265 := by decide +kernel

private theorem ok_root_1_2_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix11265 = some suffix11298 := by decide +kernel

private theorem ok_root_1_2_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r suffix11298 = some suffix11329 := by decide +kernel

private theorem ok_root_1_2_9_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l suffix11329 = some suffix11330 := by decide +kernel

private theorem ok_root_1_2_9_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r suffix11330 = some suffix11331 := by decide +kernel

private theorem ok_root_1_2_9_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l suffix11331 = some suffix11332 := by decide +kernel

private theorem ok_root_1_2_9_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r suffix11332 = some suffix11333 := by decide +kernel

private theorem ok_root_1_2_9_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l suffix11333 = some suffix11365 := by decide +kernel

private theorem ok_root_1_2_9_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r suffix11365 = some suffix11397 := by decide +kernel

private theorem ok_root_1_2_9_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l suffix11397 = some suffix11428 := by decide +kernel

private theorem ok_root_1_2_9_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r suffix11428 = some suffix11461 := by decide +kernel

private theorem ok_root_1_2_9_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.l suffix11461 = some suffix11462 := by decide +kernel

private theorem ok_root_1_2_9_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.l.l T4_2.l.l T5_9.l.r suffix11462 = some suffix11462 := by decide +kernel

private theorem ok_root_1_2_9_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.l suffix11462 = some suffix11462 := by decide +kernel

private theorem ok_root_1_2_9_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.l.l T4_2.l.r T5_9.l.r suffix11462 = some suffix11462 := by decide +kernel

private theorem ok_root_1_2_9_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.l suffix11462 = some suffix11463 := by decide +kernel

private theorem ok_root_1_2_9_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.l.r T4_2.l.l T5_9.l.r suffix11463 = some suffix11464 := by decide +kernel

private theorem ok_root_1_2_9_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.l suffix11464 = some suffix11477 := by decide +kernel

private theorem ok_root_1_2_9_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.l.r T4_2.l.r T5_9.l.r suffix11477 = some suffix11478 := by decide +kernel

private theorem ok_root_1_2_9_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.l suffix11478 = some suffix11478 := by decide +kernel

private theorem ok_root_1_2_9_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.l.l T4_2.l.l T5_9.l.r suffix11478 = some suffix11478 := by decide +kernel

private theorem ok_root_1_2_9_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.l suffix11478 = some suffix11478 := by decide +kernel

private theorem ok_root_1_2_9_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.l.l T4_2.l.r T5_9.l.r suffix11478 = some suffix11478 := by decide +kernel

private theorem ok_root_1_2_9_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.l suffix11478 = some suffix11488 := by decide +kernel

private theorem ok_root_1_2_9_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.l.r T4_2.l.l T5_9.l.r suffix11488 = some suffix11489 := by decide +kernel

private theorem ok_root_1_2_9_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.l suffix11489 = some suffix11498 := by decide +kernel

private theorem ok_root_1_2_9_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.l.r T4_2.l.r T5_9.l.r suffix11498 = some suffix11513 := by decide +kernel

private theorem ok_root_1_2_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_2.l T5_9.l suffix11196 = some suffix11513 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_4.r T3_1.l T4_2.l T5_9.l suffix11197 = some suffix11513
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11198)
            · exact ok_root_1_2_9_b24_b0
            · exact ok_root_1_2_9_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11200)
            · exact ok_root_1_2_9_b24_b2
            · exact ok_root_1_2_9_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11234)
            · exact ok_root_1_2_9_b24_b4
            · exact ok_root_1_2_9_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11298)
            · exact ok_root_1_2_9_b24_b6
            · exact ok_root_1_2_9_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11330)
            · exact ok_root_1_2_9_b24_b8
            · exact ok_root_1_2_9_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11332)
            · exact ok_root_1_2_9_b24_b10
            · exact ok_root_1_2_9_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11365)
            · exact ok_root_1_2_9_b24_b12
            · exact ok_root_1_2_9_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
            · exact ok_root_1_2_9_b24_b14
            · exact ok_root_1_2_9_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_1_2_9_b24_b16
            · exact ok_root_1_2_9_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_1_2_9_b24_b18
            · exact ok_root_1_2_9_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11463)
            · exact ok_root_1_2_9_b24_b20
            · exact ok_root_1_2_9_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11477)
            · exact ok_root_1_2_9_b24_b22
            · exact ok_root_1_2_9_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
            · exact ok_root_1_2_9_b24_b24
            · exact ok_root_1_2_9_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11478)
            · exact ok_root_1_2_9_b24_b26
            · exact ok_root_1_2_9_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11488)
            · exact ok_root_1_2_9_b24_b28
            · exact ok_root_1_2_9_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11498)
            · exact ok_root_1_2_9_b24_b30
            · exact ok_root_1_2_9_b24_b31

private theorem ok_root_1_2_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_2.l T5_9.r suffix11513 = some suffix11522 := by decide +kernel

private theorem ok_root_1_2_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.l T4_2.r T5_9.l suffix11522 = some suffix11648 := by decide +kernel

private theorem ok_root_1_2_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.l.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.l T4_2.r T5_9.r suffix11648 = some suffix11653 := by decide +kernel

private theorem ok_root_1_2_9_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.l suffix11654 = some suffix11687 := by decide +kernel

private theorem ok_root_1_2_9_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.r suffix11687 = some suffix11720 := by decide +kernel

private theorem ok_root_1_2_9_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.l suffix11720 = some suffix11753 := by decide +kernel

private theorem ok_root_1_2_9_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.r suffix11753 = some suffix11786 := by decide +kernel

private theorem ok_root_1_2_9_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.l suffix11786 = some suffix11819 := by decide +kernel

private theorem ok_root_1_2_9_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.r suffix11819 = some suffix11852 := by decide +kernel

private theorem ok_root_1_2_9_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.l suffix11852 = some suffix11885 := by decide +kernel

private theorem ok_root_1_2_9_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.r suffix11885 = some suffix11918 := by decide +kernel

private theorem ok_root_1_2_9_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.l suffix11918 = some suffix11951 := by decide +kernel

private theorem ok_root_1_2_9_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.r suffix11951 = some suffix11984 := by decide +kernel

private theorem ok_root_1_2_9_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.l suffix11984 = some suffix12017 := by decide +kernel

private theorem ok_root_1_2_9_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.r suffix12017 = some suffix12050 := by decide +kernel

private theorem ok_root_1_2_9_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.l suffix12050 = some suffix12082 := by decide +kernel

private theorem ok_root_1_2_9_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.r suffix12082 = some suffix12115 := by decide +kernel

private theorem ok_root_1_2_9_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.l suffix12115 = some suffix12148 := by decide +kernel

private theorem ok_root_1_2_9_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.r suffix12148 = some suffix12181 := by decide +kernel

private theorem ok_root_1_2_9_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.l suffix12181 = some suffix12214 := by decide +kernel

private theorem ok_root_1_2_9_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.l T5_9.l.r suffix12214 = some suffix12244 := by decide +kernel

private theorem ok_root_1_2_9_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.l suffix12244 = some suffix12276 := by decide +kernel

private theorem ok_root_1_2_9_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.l.r T5_9.l.r suffix12276 = some suffix12306 := by decide +kernel

private theorem ok_root_1_2_9_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.l suffix12306 = some suffix12307 := by decide +kernel

private theorem ok_root_1_2_9_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.l T5_9.l.r suffix12307 = some suffix12308 := by decide +kernel

private theorem ok_root_1_2_9_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.l suffix12308 = some suffix12341 := by decide +kernel

private theorem ok_root_1_2_9_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.l.r T5_9.l.r suffix12341 = some suffix12342 := by decide +kernel

private theorem ok_root_1_2_9_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.l suffix12342 = some suffix12369 := by decide +kernel

private theorem ok_root_1_2_9_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.l T5_9.l.r suffix12369 = some suffix12402 := by decide +kernel

private theorem ok_root_1_2_9_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.l suffix12402 = some suffix12433 := by decide +kernel

private theorem ok_root_1_2_9_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.l.r T5_9.l.r suffix12433 = some suffix12466 := by decide +kernel

private theorem ok_root_1_2_9_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.l suffix12466 = some suffix12467 := by decide +kernel

private theorem ok_root_1_2_9_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.l T5_9.l.r suffix12467 = some suffix12493 := by decide +kernel

private theorem ok_root_1_2_9_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.l suffix12493 = some suffix12525 := by decide +kernel

private theorem ok_root_1_2_9_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.l.r T5_9.l.r suffix12525 = some suffix12558 := by decide +kernel

private theorem ok_root_1_2_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_2.l T5_9.l suffix11653 = some suffix12558 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_4.r T3_1.r T4_2.l T5_9.l suffix11654 = some suffix12558
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12181)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11687)
            · exact ok_root_1_2_9_b28_b0
            · exact ok_root_1_2_9_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11753)
            · exact ok_root_1_2_9_b28_b2
            · exact ok_root_1_2_9_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11819)
            · exact ok_root_1_2_9_b28_b4
            · exact ok_root_1_2_9_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11885)
            · exact ok_root_1_2_9_b28_b6
            · exact ok_root_1_2_9_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11951)
            · exact ok_root_1_2_9_b28_b8
            · exact ok_root_1_2_9_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12017)
            · exact ok_root_1_2_9_b28_b10
            · exact ok_root_1_2_9_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12082)
            · exact ok_root_1_2_9_b28_b12
            · exact ok_root_1_2_9_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12148)
            · exact ok_root_1_2_9_b28_b14
            · exact ok_root_1_2_9_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12214)
            · exact ok_root_1_2_9_b28_b16
            · exact ok_root_1_2_9_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12276)
            · exact ok_root_1_2_9_b28_b18
            · exact ok_root_1_2_9_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
            · exact ok_root_1_2_9_b28_b20
            · exact ok_root_1_2_9_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12341)
            · exact ok_root_1_2_9_b28_b22
            · exact ok_root_1_2_9_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12369)
            · exact ok_root_1_2_9_b28_b24
            · exact ok_root_1_2_9_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_1_2_9_b28_b26
            · exact ok_root_1_2_9_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12467)
            · exact ok_root_1_2_9_b28_b28
            · exact ok_root_1_2_9_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12525)
            · exact ok_root_1_2_9_b28_b30
            · exact ok_root_1_2_9_b28_b31

private theorem ok_root_1_2_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.l.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_2.l T5_9.r suffix12558 = some suffix12667 := by decide +kernel

private theorem ok_root_1_2_9_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.l suffix12668 = some suffix12701 := by decide +kernel

private theorem ok_root_1_2_9_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.r suffix12701 = some suffix12731 := by decide +kernel

private theorem ok_root_1_2_9_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.l suffix12731 = some suffix12749 := by decide +kernel

private theorem ok_root_1_2_9_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.r suffix12749 = some suffix12760 := by decide +kernel

private theorem ok_root_1_2_9_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.l suffix12760 = some suffix12793 := by decide +kernel

private theorem ok_root_1_2_9_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.r suffix12793 = some suffix12826 := by decide +kernel

private theorem ok_root_1_2_9_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.l suffix12826 = some suffix12827 := by decide +kernel

private theorem ok_root_1_2_9_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.r suffix12827 = some suffix12828 := by decide +kernel

private theorem ok_root_1_2_9_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.l suffix12828 = some suffix12861 := by decide +kernel

private theorem ok_root_1_2_9_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.r suffix12861 = some suffix12894 := by decide +kernel

private theorem ok_root_1_2_9_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.l suffix12894 = some suffix12920 := by decide +kernel

private theorem ok_root_1_2_9_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.r suffix12920 = some suffix12950 := by decide +kernel

private theorem ok_root_1_2_9_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.l suffix12950 = some suffix12983 := by decide +kernel

private theorem ok_root_1_2_9_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.r suffix12983 = some suffix13016 := by decide +kernel

private theorem ok_root_1_2_9_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.l suffix13016 = some suffix13045 := by decide +kernel

private theorem ok_root_1_2_9_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.l T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.r suffix13045 = some suffix13078 := by decide +kernel

private theorem ok_root_1_2_9_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.l suffix13078 = some suffix13097 := by decide +kernel

private theorem ok_root_1_2_9_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.r.l T5_9.l.r suffix13097 = some suffix13113 := by decide +kernel

private theorem ok_root_1_2_9_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.l suffix13113 = some suffix13114 := by decide +kernel

private theorem ok_root_1_2_9_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.l T4_2.r.r T5_9.l.r suffix13114 = some suffix13115 := by decide +kernel

private theorem ok_root_1_2_9_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.l suffix13115 = some suffix13138 := by decide +kernel

private theorem ok_root_1_2_9_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.r.l T5_9.l.r suffix13138 = some suffix13139 := by decide +kernel

private theorem ok_root_1_2_9_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.l suffix13139 = some suffix13140 := by decide +kernel

private theorem ok_root_1_2_9_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.l.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.l T3_1.r.r T4_2.r.r T5_9.l.r suffix13140 = some suffix13141 := by decide +kernel

private theorem ok_root_1_2_9_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.l suffix13141 = some suffix13162 := by decide +kernel

private theorem ok_root_1_2_9_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.r.l T5_9.l.r suffix13162 = some suffix13193 := by decide +kernel

private theorem ok_root_1_2_9_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.l suffix13193 = some suffix13196 := by decide +kernel

private theorem ok_root_1_2_9_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.l T4_2.r.r T5_9.l.r suffix13196 = some suffix13208 := by decide +kernel

private theorem ok_root_1_2_9_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.l suffix13208 = some suffix13237 := by decide +kernel

private theorem ok_root_1_2_9_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.r.l T5_9.l.r suffix13237 = some suffix13270 := by decide +kernel

private theorem ok_root_1_2_9_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.l suffix13270 = some suffix13271 := by decide +kernel

private theorem ok_root_1_2_9_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_4.r.r.v).add T3_1.r.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_11.r.r T2_4.r.r T3_1.r.r T4_2.r.r T5_9.l.r suffix13271 = some suffix13272 := by decide +kernel

private theorem ok_root_1_2_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.l.v) T1_11.r T2_4.r T3_1.r T4_2.r T5_9.l suffix12667 = some suffix13272 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_4.r T3_1.r T4_2.r T5_9.l suffix12668 = some suffix13272
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13078)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12731)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12701)
            · exact ok_root_1_2_9_b30_b0
            · exact ok_root_1_2_9_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12749)
            · exact ok_root_1_2_9_b30_b2
            · exact ok_root_1_2_9_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12793)
            · exact ok_root_1_2_9_b30_b4
            · exact ok_root_1_2_9_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
            · exact ok_root_1_2_9_b30_b6
            · exact ok_root_1_2_9_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12861)
            · exact ok_root_1_2_9_b30_b8
            · exact ok_root_1_2_9_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
            · exact ok_root_1_2_9_b30_b10
            · exact ok_root_1_2_9_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12983)
            · exact ok_root_1_2_9_b30_b12
            · exact ok_root_1_2_9_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13045)
            · exact ok_root_1_2_9_b30_b14
            · exact ok_root_1_2_9_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13141)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13097)
            · exact ok_root_1_2_9_b30_b16
            · exact ok_root_1_2_9_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13114)
            · exact ok_root_1_2_9_b30_b18
            · exact ok_root_1_2_9_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13138)
            · exact ok_root_1_2_9_b30_b20
            · exact ok_root_1_2_9_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13140)
            · exact ok_root_1_2_9_b30_b22
            · exact ok_root_1_2_9_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13162)
            · exact ok_root_1_2_9_b30_b24
            · exact ok_root_1_2_9_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13196)
            · exact ok_root_1_2_9_b30_b26
            · exact ok_root_1_2_9_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13237)
            · exact ok_root_1_2_9_b30_b28
            · exact ok_root_1_2_9_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13271)
            · exact ok_root_1_2_9_b30_b30
            · exact ok_root_1_2_9_b30_b31

private theorem ok_root_1_2_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_11.r T2_4.r T3_1.r T4_2.r T5_9.r suffix13272 = some suffix13373 := by decide +kernel

private theorem ok_root_1_2_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_9.v) T1_11 T2_4 T3_1 T4_2 T5_9 suffix7487 = some suffix13373 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_2 T5_9 suffix7488 = some suffix13373
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10875)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8119)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7645)
            · exact ok_root_1_2_9_b0
            · exact ok_root_1_2_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_1_2_9_b2
            · exact ok_root_1_2_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
            · exact ok_root_1_2_9_b4
            · exact ok_root_1_2_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
            · exact ok_root_1_2_9_b6
            · exact ok_root_1_2_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
            · exact ok_root_1_2_9_b8
            · exact ok_root_1_2_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
            · exact ok_root_1_2_9_b10
            · exact ok_root_1_2_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9920)
            · exact ok_root_1_2_9_b12
            · exact ok_root_1_2_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10773)
            · exact ok_root_1_2_9_b14
            · exact ok_root_1_2_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10947)
            · exact ok_root_1_2_9_b16
            · exact ok_root_1_2_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
            · exact ok_root_1_2_9_b18
            · exact ok_root_1_2_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11147)
            · exact ok_root_1_2_9_b20
            · exact ok_root_1_2_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
            · exact ok_root_1_2_9_b22
            · exact ok_root_1_2_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11513)
            · exact ok_root_1_2_9_b24
            · exact ok_root_1_2_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
            · exact ok_root_1_2_9_b26
            · exact ok_root_1_2_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12558)
            · exact ok_root_1_2_9_b28
            · exact ok_root_1_2_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13272)
            · exact ok_root_1_2_9_b30
            · exact ok_root_1_2_9_b31

private theorem ok_root_1_2_10 : run_root_1_2 T5_10 suffix13373 = some suffix13375 := by decide +kernel

private theorem ok_root_1_2_11 : run_root_1_2 T5_11 suffix13375 = some suffix13375 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix2721 = some suffix13375 := by
  have h12 : allH [] run_root_1_2 suffix13375 = some suffix13375 := rfl
  have h11 := prepend (f := run_root_1_2) ok_root_1_2_11 h12
  have h10 := prepend (f := run_root_1_2) ok_root_1_2_10 h11
  have h9 := prepend (f := run_root_1_2) ok_root_1_2_9 h10
  have h8 := prepend (f := run_root_1_2) ok_root_1_2_8 h9
  have h7 := prepend (f := run_root_1_2) ok_root_1_2_7 h8
  have h6 := prepend (f := run_root_1_2) ok_root_1_2_6 h7
  have h5 := prepend (f := run_root_1_2) ok_root_1_2_5 h6
  have h4 := prepend (f := run_root_1_2) ok_root_1_2_4 h5
  have h3 := prepend (f := run_root_1_2) ok_root_1_2_3 h4
  have h2 := prepend (f := run_root_1_2) ok_root_1_2_2 h3
  have h1 := prepend (f := run_root_1_2) ok_root_1_2_1 h2
  have h0 := prepend (f := run_root_1_2) ok_root_1_2_0 h1
  exact h0

private theorem ok_root_1_3 : run_root_1 T4_3 suffix13375 = some suffix13431 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix13431 = some suffix13437 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix13437 = some suffix13441 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix13441 = some suffix13441 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix13441 := by
  have h12 : allH [] run_root_1 suffix13441 = some suffix13441 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_2.v).add v.v) T1_11 T2_4 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix13441 = some suffix13442 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix13442 = some suffix13479 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix13479 = some suffix13712 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix13712 = some suffix13722 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix13722 = some suffix13723 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix13723 = some suffix13723 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix13723 = some suffix13724 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix13724 = some suffix13726 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix13726 = some suffix13728 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix13728 = some suffix13730 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix13730 = some suffix13732 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix13732 = some suffix13732 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix13441 = some suffix13732 := by
  have h12 : allH [] run_root_2 suffix13732 = some suffix13732 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix13732 = some suffix13778 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_4.v).add v.v) T1_11 T2_4 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix13778 = some suffix13781 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix13781 = some suffix13981 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix13981 = some suffix14114 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix14114 = some suffix14116 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix14116 = some suffix14116 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix14116 = some suffix14116 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix14116 = some suffix14116 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix14116 = some suffix14117 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix14117 = some suffix14119 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix14119 = some suffix14123 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix14123 = some suffix14131 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14131 = some suffix14134 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix13778 = some suffix14134 := by
  have h12 : allH [] run_root_4 suffix14134 = some suffix14134 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14134 = some suffix14177 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14177 = some suffix14186 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14186 = some suffix14193 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14193 = some suffix14212 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14212 = some suffix14243 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14243 = some suffix14256 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14256 = some suffix14266 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_4.v) T1_11 T2_4 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_4 L3 L4 L5 hs_11_4 = true := by
  rw [Replay11_04.original]
  exact Replay11_04.checked
#print axioms sub2_11_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
