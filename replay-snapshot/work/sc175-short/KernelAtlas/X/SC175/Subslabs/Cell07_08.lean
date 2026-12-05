import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_8.v).add v.v) T1_7 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add v.v) T1_7 T2_8 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix55 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix55 = some suffix59 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix59 = some suffix59 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix59 = some suffix61 := by decide +kernel

private noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_9.v).add v.v) T1_7 T2_8 T3_1 T4_9 v

private theorem ok_root_1_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.l suffix62 = some suffix66 := by decide +kernel

private theorem ok_root_1_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_0.r suffix66 = some suffix83 := by decide +kernel

private theorem ok_root_1_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.l suffix83 = some suffix216 := by decide +kernel

private theorem ok_root_1_9_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l suffix217 = some suffix218 := by decide +kernel

private theorem ok_root_1_9_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r suffix218 = some suffix219 := by decide +kernel

private theorem ok_root_1_9_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l suffix219 = some suffix220 := by decide +kernel

private theorem ok_root_1_9_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r suffix220 = some suffix221 := by decide +kernel

private theorem ok_root_1_9_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l suffix221 = some suffix254 := by decide +kernel

private theorem ok_root_1_9_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r suffix254 = some suffix281 := by decide +kernel

private theorem ok_root_1_9_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l suffix281 = some suffix314 := by decide +kernel

private theorem ok_root_1_9_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r suffix314 = some suffix347 := by decide +kernel

private theorem ok_root_1_9_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l suffix347 = some suffix348 := by decide +kernel

private theorem ok_root_1_9_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_1_9_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l suffix349 = some suffix350 := by decide +kernel

private theorem ok_root_1_9_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r suffix350 = some suffix351 := by decide +kernel

private theorem ok_root_1_9_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l suffix351 = some suffix378 := by decide +kernel

private theorem ok_root_1_9_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r suffix378 = some suffix408 := by decide +kernel

private theorem ok_root_1_9_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l suffix408 = some suffix441 := by decide +kernel

private theorem ok_root_1_9_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r suffix441 = some suffix474 := by decide +kernel

private theorem ok_root_1_9_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.l suffix474 = some suffix475 := by decide +kernel

private theorem ok_root_1_9_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.l T5_0.r.r suffix475 = some suffix476 := by decide +kernel

private theorem ok_root_1_9_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.l suffix476 = some suffix477 := by decide +kernel

private theorem ok_root_1_9_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_9.r.r T5_0.r.r suffix477 = some suffix478 := by decide +kernel

private theorem ok_root_1_9_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.l suffix478 = some suffix507 := by decide +kernel

private theorem ok_root_1_9_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.l T5_0.r.r suffix507 = some suffix530 := by decide +kernel

private theorem ok_root_1_9_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.l suffix530 = some suffix563 := by decide +kernel

private theorem ok_root_1_9_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_9.r.r T5_0.r.r suffix563 = some suffix595 := by decide +kernel

private theorem ok_root_1_9_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.l suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_1_9_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.l T5_0.r.r suffix596 = some suffix597 := by decide +kernel

private theorem ok_root_1_9_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.l suffix597 = some suffix598 := by decide +kernel

private theorem ok_root_1_9_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_9.r.r T5_0.r.r suffix598 = some suffix599 := by decide +kernel

private theorem ok_root_1_9_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.l suffix599 = some suffix621 := by decide +kernel

private theorem ok_root_1_9_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.l T5_0.r.r suffix621 = some suffix654 := by decide +kernel

private theorem ok_root_1_9_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.l suffix654 = some suffix687 := by decide +kernel

private theorem ok_root_1_9_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_9.r.r T5_0.r.r suffix687 = some suffix720 := by decide +kernel

private theorem ok_root_1_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.r suffix216 = some suffix720 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.l T4_9.r T5_0.r suffix217 = some suffix720
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_1_9_0_b3_b0
            · exact ok_root_1_9_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix220)
            · exact ok_root_1_9_0_b3_b2
            · exact ok_root_1_9_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_1_9_0_b3_b4
            · exact ok_root_1_9_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_1_9_0_b3_b6
            · exact ok_root_1_9_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_1_9_0_b3_b8
            · exact ok_root_1_9_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
            · exact ok_root_1_9_0_b3_b10
            · exact ok_root_1_9_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
            · exact ok_root_1_9_0_b3_b12
            · exact ok_root_1_9_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_1_9_0_b3_b14
            · exact ok_root_1_9_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_1_9_0_b3_b16
            · exact ok_root_1_9_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_1_9_0_b3_b18
            · exact ok_root_1_9_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
            · exact ok_root_1_9_0_b3_b20
            · exact ok_root_1_9_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_1_9_0_b3_b22
            · exact ok_root_1_9_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_1_9_0_b3_b24
            · exact ok_root_1_9_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
            · exact ok_root_1_9_0_b3_b26
            · exact ok_root_1_9_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_1_9_0_b3_b28
            · exact ok_root_1_9_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_1_9_0_b3_b30
            · exact ok_root_1_9_0_b3_b31

private theorem ok_root_1_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.l suffix720 = some suffix722 := by decide +kernel

private theorem ok_root_1_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_0.r suffix722 = some suffix727 := by decide +kernel

private theorem ok_root_1_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_0.l suffix727 = some suffix846 := by decide +kernel

private theorem ok_root_1_9_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l suffix847 = some suffix872 := by decide +kernel

private theorem ok_root_1_9_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r suffix872 = some suffix886 := by decide +kernel

private theorem ok_root_1_9_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l suffix886 = some suffix919 := by decide +kernel

private theorem ok_root_1_9_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r suffix919 = some suffix950 := by decide +kernel

private theorem ok_root_1_9_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l suffix950 = some suffix951 := by decide +kernel

private theorem ok_root_1_9_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r suffix951 = some suffix952 := by decide +kernel

private theorem ok_root_1_9_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l suffix952 = some suffix973 := by decide +kernel

private theorem ok_root_1_9_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r suffix973 = some suffix974 := by decide +kernel

private theorem ok_root_1_9_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l suffix974 = some suffix989 := by decide +kernel

private theorem ok_root_1_9_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r suffix989 = some suffix1010 := by decide +kernel

private theorem ok_root_1_9_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l suffix1010 = some suffix1043 := by decide +kernel

private theorem ok_root_1_9_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.r suffix1043 = some suffix1076 := by decide +kernel

private theorem ok_root_1_9_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.l suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_1_9_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.r suffix1077 = some suffix1078 := by decide +kernel

private theorem ok_root_1_9_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.l suffix1078 = some suffix1102 := by decide +kernel

private theorem ok_root_1_9_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.r suffix1102 = some suffix1128 := by decide +kernel

private theorem ok_root_1_9_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.l suffix1128 = some suffix1149 := by decide +kernel

private theorem ok_root_1_9_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.l T5_0.r.r suffix1149 = some suffix1166 := by decide +kernel

private theorem ok_root_1_9_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.l suffix1166 = some suffix1199 := by decide +kernel

private theorem ok_root_1_9_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_9.r.r T5_0.r.r suffix1199 = some suffix1232 := by decide +kernel

private theorem ok_root_1_9_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.l suffix1232 = some suffix1233 := by decide +kernel

private theorem ok_root_1_9_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.l T5_0.r.r suffix1233 = some suffix1234 := by decide +kernel

private theorem ok_root_1_9_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.l suffix1234 = some suffix1255 := by decide +kernel

private theorem ok_root_1_9_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_9.r.r T5_0.r.r suffix1255 = some suffix1256 := by decide +kernel

private theorem ok_root_1_9_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.l suffix1256 = some suffix1272 := by decide +kernel

private theorem ok_root_1_9_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.l T5_0.r.r suffix1272 = some suffix1296 := by decide +kernel

private theorem ok_root_1_9_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.l suffix1296 = some suffix1329 := by decide +kernel

private theorem ok_root_1_9_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_9.r.r T5_0.r.r suffix1329 = some suffix1362 := by decide +kernel

private theorem ok_root_1_9_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.l suffix1362 = some suffix1363 := by decide +kernel

private theorem ok_root_1_9_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_9.r.l T5_0.r.r suffix1363 = some suffix1364 := by decide +kernel

private theorem ok_root_1_9_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.l suffix1364 = some suffix1390 := by decide +kernel

private theorem ok_root_1_9_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_9.r.r T5_0.r.r suffix1390 = some suffix1423 := by decide +kernel

private theorem ok_root_1_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_0.r suffix846 = some suffix1423 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.r T4_9.r T5_0.r suffix847 = some suffix1423
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_1_9_0_b7_b0
            · exact ok_root_1_9_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_1_9_0_b7_b2
            · exact ok_root_1_9_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_1_9_0_b7_b4
            · exact ok_root_1_9_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix973)
            · exact ok_root_1_9_0_b7_b6
            · exact ok_root_1_9_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix989)
            · exact ok_root_1_9_0_b7_b8
            · exact ok_root_1_9_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_1_9_0_b7_b10
            · exact ok_root_1_9_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_1_9_0_b7_b12
            · exact ok_root_1_9_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
            · exact ok_root_1_9_0_b7_b14
            · exact ok_root_1_9_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1232)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1149)
            · exact ok_root_1_9_0_b7_b16
            · exact ok_root_1_9_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_1_9_0_b7_b18
            · exact ok_root_1_9_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1233)
            · exact ok_root_1_9_0_b7_b20
            · exact ok_root_1_9_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
            · exact ok_root_1_9_0_b7_b22
            · exact ok_root_1_9_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
            · exact ok_root_1_9_0_b7_b24
            · exact ok_root_1_9_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
            · exact ok_root_1_9_0_b7_b26
            · exact ok_root_1_9_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_1_9_0_b7_b28
            · exact ok_root_1_9_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_1_9_0_b7_b30
            · exact ok_root_1_9_0_b7_b31

private theorem ok_root_1_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.l T4_9.l T5_0.l suffix1423 = some suffix1423 := by decide +kernel

private theorem ok_root_1_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.l T4_9.l T5_0.r suffix1423 = some suffix1424 := by decide +kernel

private theorem ok_root_1_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.l T4_9.r T5_0.l suffix1424 = some suffix1428 := by decide +kernel

private theorem ok_root_1_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.l T4_9.r T5_0.r suffix1428 = some suffix1612 := by decide +kernel

private theorem ok_root_1_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.r T4_9.l T5_0.l suffix1612 = some suffix1612 := by decide +kernel

private theorem ok_root_1_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.r T4_9.l T5_0.r suffix1612 = some suffix1613 := by decide +kernel

private theorem ok_root_1_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.r T4_9.r T5_0.l suffix1613 = some suffix1616 := by decide +kernel

private theorem ok_root_1_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.r T4_9.r T5_0.r suffix1616 = some suffix1829 := by decide +kernel

private theorem ok_root_1_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.l T4_9.l T5_0.l suffix1829 = some suffix1830 := by decide +kernel

private theorem ok_root_1_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.l T4_9.l T5_0.r suffix1830 = some suffix1831 := by decide +kernel

private theorem ok_root_1_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.l T4_9.r T5_0.l suffix1831 = some suffix1835 := by decide +kernel

private theorem ok_root_1_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.l T4_9.r T5_0.r suffix1835 = some suffix1931 := by decide +kernel

private theorem ok_root_1_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.r T4_9.l T5_0.l suffix1931 = some suffix1932 := by decide +kernel

private theorem ok_root_1_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.r T4_9.l T5_0.r suffix1932 = some suffix1933 := by decide +kernel

private theorem ok_root_1_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.r T4_9.r T5_0.l suffix1933 = some suffix1939 := by decide +kernel

private theorem ok_root_1_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.r T4_9.r T5_0.r suffix1939 = some suffix2066 := by decide +kernel

private theorem ok_root_1_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_9.l T5_0.l suffix2066 = some suffix2066 := by decide +kernel

private theorem ok_root_1_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_9.l T5_0.r suffix2066 = some suffix2067 := by decide +kernel

private theorem ok_root_1_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_9.r T5_0.l suffix2067 = some suffix2067 := by decide +kernel

private theorem ok_root_1_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_9.r T5_0.r suffix2067 = some suffix2101 := by decide +kernel

private theorem ok_root_1_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_9.l T5_0.l suffix2101 = some suffix2101 := by decide +kernel

private theorem ok_root_1_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_9.l T5_0.r suffix2101 = some suffix2102 := by decide +kernel

private theorem ok_root_1_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_0.l suffix2102 = some suffix2103 := by decide +kernel

private theorem ok_root_1_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_0.r suffix2103 = some suffix2171 := by decide +kernel

private theorem ok_root_1_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_9.v).add T5_0.v) T1_7 T2_8 T3_1 T4_9 T5_0 suffix61 = some suffix2171 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_9 T5_0 suffix62 = some suffix2171
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix83)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix66)
            · exact ok_root_1_9_0_b0
            · exact ok_root_1_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix216)
            · exact ok_root_1_9_0_b2
            · exact ok_root_1_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix722)
            · exact ok_root_1_9_0_b4
            · exact ok_root_1_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix846)
            · exact ok_root_1_9_0_b6
            · exact ok_root_1_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
            · exact ok_root_1_9_0_b8
            · exact ok_root_1_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_1_9_0_b10
            · exact ok_root_1_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1612)
            · exact ok_root_1_9_0_b12
            · exact ok_root_1_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_1_9_0_b14
            · exact ok_root_1_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1830)
            · exact ok_root_1_9_0_b16
            · exact ok_root_1_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_1_9_0_b18
            · exact ok_root_1_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
            · exact ok_root_1_9_0_b20
            · exact ok_root_1_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1939)
            · exact ok_root_1_9_0_b22
            · exact ok_root_1_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
            · exact ok_root_1_9_0_b24
            · exact ok_root_1_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_1_9_0_b26
            · exact ok_root_1_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_1_9_0_b28
            · exact ok_root_1_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_1_9_0_b30
            · exact ok_root_1_9_0_b31

private theorem ok_root_1_9_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_1.l suffix2172 = some suffix2174 := by decide +kernel

private theorem ok_root_1_9_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_9.l T5_1.r suffix2174 = some suffix2174 := by decide +kernel

private theorem ok_root_1_9_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_1.l suffix2174 = some suffix2272 := by decide +kernel

private theorem ok_root_1_9_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_9.r T5_1.r suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_1_9_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_1.l suffix2273 = some suffix2274 := by decide +kernel

private theorem ok_root_1_9_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.r T4_9.l T5_1.r suffix2274 = some suffix2274 := by decide +kernel

private theorem ok_root_1_9_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_1.l suffix2274 = some suffix2363 := by decide +kernel

private theorem ok_root_1_9_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.r T4_9.r T5_1.r suffix2363 = some suffix2363 := by decide +kernel

private theorem ok_root_1_9_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.l T4_9.l T5_1.l suffix2363 = some suffix2364 := by decide +kernel

private theorem ok_root_1_9_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.l T4_9.l T5_1.r suffix2364 = some suffix2364 := by decide +kernel

private theorem ok_root_1_9_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.l T4_9.r T5_1.l suffix2364 = some suffix2505 := by decide +kernel

private theorem ok_root_1_9_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.l T4_9.r T5_1.r suffix2505 = some suffix2508 := by decide +kernel

private theorem ok_root_1_9_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.r T4_9.l T5_1.l suffix2508 = some suffix2509 := by decide +kernel

private theorem ok_root_1_9_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.r T4_9.l T5_1.r suffix2509 = some suffix2509 := by decide +kernel

private theorem ok_root_1_9_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.r T4_9.r T5_1.l suffix2509 = some suffix2714 := by decide +kernel

private theorem ok_root_1_9_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.r T4_9.r T5_1.r suffix2714 = some suffix2717 := by decide +kernel

private theorem ok_root_1_9_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.l T4_9.l T5_1.l suffix2717 = some suffix2718 := by decide +kernel

private theorem ok_root_1_9_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.l T4_9.l T5_1.r suffix2718 = some suffix2718 := by decide +kernel

private theorem ok_root_1_9_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.l T4_9.r T5_1.l suffix2718 = some suffix2760 := by decide +kernel

private theorem ok_root_1_9_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.l T4_9.r T5_1.r suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_1_9_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.r T4_9.l T5_1.l suffix2761 = some suffix2762 := by decide +kernel

private theorem ok_root_1_9_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.r T4_9.l T5_1.r suffix2762 = some suffix2762 := by decide +kernel

private theorem ok_root_1_9_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.r T4_9.r T5_1.l suffix2762 = some suffix2843 := by decide +kernel

private theorem ok_root_1_9_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.r T4_9.r T5_1.r suffix2843 = some suffix2844 := by decide +kernel

private theorem ok_root_1_9_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.l T4_9.l T5_1.l suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_1_9_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.l T4_9.l T5_1.r suffix2845 = some suffix2845 := by decide +kernel

private theorem ok_root_1_9_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.l T4_9.r T5_1.l suffix2845 = some suffix2942 := by decide +kernel

private theorem ok_root_1_9_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.l T4_9.r T5_1.r suffix2942 = some suffix2946 := by decide +kernel

private theorem ok_root_1_9_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_9.l T5_1.l suffix2946 = some suffix2947 := by decide +kernel

private theorem ok_root_1_9_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_9.l T5_1.r suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_1_9_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.l suffix2947 = some suffix3126 := by decide +kernel

private theorem ok_root_1_9_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_9.r T5_1.r suffix3126 = some suffix3133 := by decide +kernel

private theorem ok_root_1_9_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_9.v).add T5_1.v) T1_7 T2_8 T3_1 T4_9 T5_1 suffix2171 = some suffix3133 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_9 T5_1 suffix2172 = some suffix3133
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2174)
            · exact ok_root_1_9_1_b0
            · exact ok_root_1_9_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_1_9_1_b2
            · exact ok_root_1_9_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
            · exact ok_root_1_9_1_b4
            · exact ok_root_1_9_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_1_9_1_b6
            · exact ok_root_1_9_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_1_9_1_b8
            · exact ok_root_1_9_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_1_9_1_b10
            · exact ok_root_1_9_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_1_9_1_b12
            · exact ok_root_1_9_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
            · exact ok_root_1_9_1_b14
            · exact ok_root_1_9_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
            · exact ok_root_1_9_1_b16
            · exact ok_root_1_9_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_1_9_1_b18
            · exact ok_root_1_9_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_1_9_1_b20
            · exact ok_root_1_9_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2843)
            · exact ok_root_1_9_1_b22
            · exact ok_root_1_9_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_1_9_1_b24
            · exact ok_root_1_9_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2942)
            · exact ok_root_1_9_1_b26
            · exact ok_root_1_9_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_1_9_1_b28
            · exact ok_root_1_9_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_1_9_1_b30
            · exact ok_root_1_9_1_b31

private theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix3133 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix3134 = some suffix3134 := by decide +kernel

private theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix3134 = some suffix3137 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix61 = some suffix3137 := by
  have h12 : allH [] run_root_1_9 suffix3137 = some suffix3137 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

private noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add v.v) T1_7 T2_8 T3_1 T4_10 v

private theorem ok_root_1_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.l suffix3138 = some suffix3270 := by decide +kernel

private theorem ok_root_1_10_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix3271 = some suffix3272 := by decide +kernel

private theorem ok_root_1_10_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix3272 = some suffix3273 := by decide +kernel

private theorem ok_root_1_10_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix3273 = some suffix3274 := by decide +kernel

private theorem ok_root_1_10_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix3274 = some suffix3275 := by decide +kernel

private theorem ok_root_1_10_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix3275 = some suffix3308 := by decide +kernel

private theorem ok_root_1_10_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix3308 = some suffix3341 := by decide +kernel

private theorem ok_root_1_10_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix3341 = some suffix3373 := by decide +kernel

private theorem ok_root_1_10_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix3373 = some suffix3406 := by decide +kernel

private theorem ok_root_1_10_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix3406 = some suffix3407 := by decide +kernel

private theorem ok_root_1_10_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix3407 = some suffix3408 := by decide +kernel

private theorem ok_root_1_10_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix3408 = some suffix3409 := by decide +kernel

private theorem ok_root_1_10_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix3409 = some suffix3410 := by decide +kernel

private theorem ok_root_1_10_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix3410 = some suffix3443 := by decide +kernel

private theorem ok_root_1_10_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix3443 = some suffix3476 := by decide +kernel

private theorem ok_root_1_10_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix3476 = some suffix3509 := by decide +kernel

private theorem ok_root_1_10_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix3509 = some suffix3542 := by decide +kernel

private theorem ok_root_1_10_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix3542 = some suffix3543 := by decide +kernel

private theorem ok_root_1_10_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix3543 = some suffix3544 := by decide +kernel

private theorem ok_root_1_10_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix3544 = some suffix3545 := by decide +kernel

private theorem ok_root_1_10_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix3545 = some suffix3546 := by decide +kernel

private theorem ok_root_1_10_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix3546 = some suffix3576 := by decide +kernel

private theorem ok_root_1_10_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix3576 = some suffix3609 := by decide +kernel

private theorem ok_root_1_10_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix3609 = some suffix3626 := by decide +kernel

private theorem ok_root_1_10_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix3626 = some suffix3652 := by decide +kernel

private theorem ok_root_1_10_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix3652 = some suffix3653 := by decide +kernel

private theorem ok_root_1_10_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix3653 = some suffix3654 := by decide +kernel

private theorem ok_root_1_10_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix3654 = some suffix3655 := by decide +kernel

private theorem ok_root_1_10_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix3655 = some suffix3656 := by decide +kernel

private theorem ok_root_1_10_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.l suffix3656 = some suffix3689 := by decide +kernel

private theorem ok_root_1_10_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.l T5_0.r.r suffix3689 = some suffix3722 := by decide +kernel

private theorem ok_root_1_10_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.l suffix3722 = some suffix3752 := by decide +kernel

private theorem ok_root_1_10_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.l.r T4_10.l.r T5_0.r.r suffix3752 = some suffix3785 := by decide +kernel

private theorem ok_root_1_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.r suffix3270 = some suffix3785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.l T4_10.l T5_0.r suffix3271 = some suffix3785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3542)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_1_10_0_b1_b0
            · exact ok_root_1_10_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
            · exact ok_root_1_10_0_b1_b2
            · exact ok_root_1_10_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3308)
            · exact ok_root_1_10_0_b1_b4
            · exact ok_root_1_10_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_1_10_0_b1_b6
            · exact ok_root_1_10_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_1_10_0_b1_b8
            · exact ok_root_1_10_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_1_10_0_b1_b10
            · exact ok_root_1_10_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3443)
            · exact ok_root_1_10_0_b1_b12
            · exact ok_root_1_10_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3509)
            · exact ok_root_1_10_0_b1_b14
            · exact ok_root_1_10_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
            · exact ok_root_1_10_0_b1_b16
            · exact ok_root_1_10_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
            · exact ok_root_1_10_0_b1_b18
            · exact ok_root_1_10_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
            · exact ok_root_1_10_0_b1_b20
            · exact ok_root_1_10_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3626)
            · exact ok_root_1_10_0_b1_b22
            · exact ok_root_1_10_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3653)
            · exact ok_root_1_10_0_b1_b24
            · exact ok_root_1_10_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_1_10_0_b1_b26
            · exact ok_root_1_10_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
            · exact ok_root_1_10_0_b1_b28
            · exact ok_root_1_10_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
            · exact ok_root_1_10_0_b1_b30
            · exact ok_root_1_10_0_b1_b31

private theorem ok_root_1_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.l suffix3785 = some suffix3788 := by decide +kernel

private theorem ok_root_1_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_0.r suffix3788 = some suffix3927 := by decide +kernel

private theorem ok_root_1_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_0.l suffix3927 = some suffix4160 := by decide +kernel

private theorem ok_root_1_10_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix4161 = some suffix4194 := by decide +kernel

private theorem ok_root_1_10_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix4194 = some suffix4227 := by decide +kernel

private theorem ok_root_1_10_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix4227 = some suffix4260 := by decide +kernel

private theorem ok_root_1_10_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix4260 = some suffix4293 := by decide +kernel

private theorem ok_root_1_10_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix4293 = some suffix4321 := by decide +kernel

private theorem ok_root_1_10_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix4321 = some suffix4322 := by decide +kernel

private theorem ok_root_1_10_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix4322 = some suffix4341 := by decide +kernel

private theorem ok_root_1_10_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix4341 = some suffix4342 := by decide +kernel

private theorem ok_root_1_10_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix4342 = some suffix4375 := by decide +kernel

private theorem ok_root_1_10_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix4375 = some suffix4408 := by decide +kernel

private theorem ok_root_1_10_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix4408 = some suffix4441 := by decide +kernel

private theorem ok_root_1_10_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix4441 = some suffix4474 := by decide +kernel

private theorem ok_root_1_10_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix4474 = some suffix4507 := by decide +kernel

private theorem ok_root_1_10_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix4507 = some suffix4540 := by decide +kernel

private theorem ok_root_1_10_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix4540 = some suffix4573 := by decide +kernel

private theorem ok_root_1_10_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix4573 = some suffix4606 := by decide +kernel

private theorem ok_root_1_10_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix4606 = some suffix4639 := by decide +kernel

private theorem ok_root_1_10_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix4639 = some suffix4672 := by decide +kernel

private theorem ok_root_1_10_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix4672 = some suffix4698 := by decide +kernel

private theorem ok_root_1_10_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix4698 = some suffix4727 := by decide +kernel

private theorem ok_root_1_10_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix4727 = some suffix4754 := by decide +kernel

private theorem ok_root_1_10_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix4754 = some suffix4780 := by decide +kernel

private theorem ok_root_1_10_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix4780 = some suffix4788 := by decide +kernel

private theorem ok_root_1_10_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix4788 = some suffix4805 := by decide +kernel

private theorem ok_root_1_10_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix4805 = some suffix4838 := by decide +kernel

private theorem ok_root_1_10_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix4838 = some suffix4871 := by decide +kernel

private theorem ok_root_1_10_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix4871 = some suffix4904 := by decide +kernel

private theorem ok_root_1_10_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix4904 = some suffix4937 := by decide +kernel

private theorem ok_root_1_10_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix4937 = some suffix4970 := by decide +kernel

private theorem ok_root_1_10_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix4970 = some suffix5003 := by decide +kernel

private theorem ok_root_1_10_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix5003 = some suffix5033 := by decide +kernel

private theorem ok_root_1_10_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix5033 = some suffix5066 := by decide +kernel

private theorem ok_root_1_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_0.r suffix4160 = some suffix5066 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.r T4_10.l T5_0.r suffix4161 = some suffix5066
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4194)
            · exact ok_root_1_10_0_b5_b0
            · exact ok_root_1_10_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
            · exact ok_root_1_10_0_b5_b2
            · exact ok_root_1_10_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_1_10_0_b5_b4
            · exact ok_root_1_10_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_1_10_0_b5_b6
            · exact ok_root_1_10_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
            · exact ok_root_1_10_0_b5_b8
            · exact ok_root_1_10_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4441)
            · exact ok_root_1_10_0_b5_b10
            · exact ok_root_1_10_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
            · exact ok_root_1_10_0_b5_b12
            · exact ok_root_1_10_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4573)
            · exact ok_root_1_10_0_b5_b14
            · exact ok_root_1_10_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
            · exact ok_root_1_10_0_b5_b16
            · exact ok_root_1_10_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
            · exact ok_root_1_10_0_b5_b18
            · exact ok_root_1_10_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_1_10_0_b5_b20
            · exact ok_root_1_10_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
            · exact ok_root_1_10_0_b5_b22
            · exact ok_root_1_10_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4838)
            · exact ok_root_1_10_0_b5_b24
            · exact ok_root_1_10_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
            · exact ok_root_1_10_0_b5_b26
            · exact ok_root_1_10_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
            · exact ok_root_1_10_0_b5_b28
            · exact ok_root_1_10_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5033)
            · exact ok_root_1_10_0_b5_b30
            · exact ok_root_1_10_0_b5_b31

private theorem ok_root_1_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.l T3_1.r T4_10.r T5_0.l suffix5066 = some suffix5079 := by decide +kernel

private theorem ok_root_1_10_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.r.l T5_0.r.l suffix5080 = some suffix5091 := by decide +kernel

private theorem ok_root_1_10_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.r.l T5_0.r.r suffix5091 = some suffix5107 := by decide +kernel

private theorem ok_root_1_10_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.r.r T5_0.r.l suffix5107 = some suffix5107 := by decide +kernel

private theorem ok_root_1_10_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.r.r T5_0.r.r suffix5107 = some suffix5108 := by decide +kernel

private theorem ok_root_1_10_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.r.l T5_0.r.l suffix5108 = some suffix5109 := by decide +kernel

private theorem ok_root_1_10_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.r.l T5_0.r.r suffix5109 = some suffix5110 := by decide +kernel

private theorem ok_root_1_10_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.r.r T5_0.r.l suffix5110 = some suffix5110 := by decide +kernel

private theorem ok_root_1_10_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.r.r T5_0.r.r suffix5110 = some suffix5110 := by decide +kernel

private theorem ok_root_1_10_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.r.l T5_0.r.l suffix5110 = some suffix5140 := by decide +kernel

private theorem ok_root_1_10_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.r.l T5_0.r.r suffix5140 = some suffix5173 := by decide +kernel

private theorem ok_root_1_10_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.r.r T5_0.r.l suffix5173 = some suffix5174 := by decide +kernel

private theorem ok_root_1_10_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.r.r T5_0.r.r suffix5174 = some suffix5185 := by decide +kernel

private theorem ok_root_1_10_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.r.l T5_0.r.l suffix5185 = some suffix5199 := by decide +kernel

private theorem ok_root_1_10_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.r.l T5_0.r.r suffix5199 = some suffix5227 := by decide +kernel

private theorem ok_root_1_10_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.r.r T5_0.r.l suffix5227 = some suffix5228 := by decide +kernel

private theorem ok_root_1_10_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.r.r T5_0.r.r suffix5228 = some suffix5231 := by decide +kernel

private theorem ok_root_1_10_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.r.l T5_0.r.l suffix5231 = some suffix5234 := by decide +kernel

private theorem ok_root_1_10_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.r.l T5_0.r.r suffix5234 = some suffix5243 := by decide +kernel

private theorem ok_root_1_10_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.r.r T5_0.r.l suffix5243 = some suffix5243 := by decide +kernel

private theorem ok_root_1_10_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.r.r T5_0.r.r suffix5243 = some suffix5243 := by decide +kernel

private theorem ok_root_1_10_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.r.l T5_0.r.l suffix5243 = some suffix5244 := by decide +kernel

private theorem ok_root_1_10_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.r.l T5_0.r.r suffix5244 = some suffix5246 := by decide +kernel

private theorem ok_root_1_10_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.r.r T5_0.r.l suffix5246 = some suffix5246 := by decide +kernel

private theorem ok_root_1_10_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.r.r T5_0.r.r suffix5246 = some suffix5246 := by decide +kernel

private theorem ok_root_1_10_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.r.l T5_0.r.l suffix5246 = some suffix5267 := by decide +kernel

private theorem ok_root_1_10_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.r.l T5_0.r.r suffix5267 = some suffix5300 := by decide +kernel

private theorem ok_root_1_10_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.r.r T5_0.r.l suffix5300 = some suffix5301 := by decide +kernel

private theorem ok_root_1_10_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.r.r T5_0.r.r suffix5301 = some suffix5308 := by decide +kernel

private theorem ok_root_1_10_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.r.l T5_0.r.l suffix5308 = some suffix5316 := by decide +kernel

private theorem ok_root_1_10_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.r.l T5_0.r.r suffix5316 = some suffix5336 := by decide +kernel

private theorem ok_root_1_10_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.r.r T5_0.r.l suffix5336 = some suffix5336 := by decide +kernel

private theorem ok_root_1_10_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.r.r T5_0.r.r suffix5336 = some suffix5337 := by decide +kernel

private theorem ok_root_1_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.l T3_1.r T4_10.r T5_0.r suffix5079 = some suffix5337 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.r T4_10.r T5_0.r suffix5080 = some suffix5337
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5091)
            · exact ok_root_1_10_0_b7_b0
            · exact ok_root_1_10_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5107)
            · exact ok_root_1_10_0_b7_b2
            · exact ok_root_1_10_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
            · exact ok_root_1_10_0_b7_b4
            · exact ok_root_1_10_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_1_10_0_b7_b6
            · exact ok_root_1_10_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
            · exact ok_root_1_10_0_b7_b8
            · exact ok_root_1_10_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_1_10_0_b7_b10
            · exact ok_root_1_10_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
            · exact ok_root_1_10_0_b7_b12
            · exact ok_root_1_10_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_1_10_0_b7_b14
            · exact ok_root_1_10_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5234)
            · exact ok_root_1_10_0_b7_b16
            · exact ok_root_1_10_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
            · exact ok_root_1_10_0_b7_b18
            · exact ok_root_1_10_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_1_10_0_b7_b20
            · exact ok_root_1_10_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_1_10_0_b7_b22
            · exact ok_root_1_10_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
            · exact ok_root_1_10_0_b7_b24
            · exact ok_root_1_10_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_1_10_0_b7_b26
            · exact ok_root_1_10_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
            · exact ok_root_1_10_0_b7_b28
            · exact ok_root_1_10_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_1_10_0_b7_b30
            · exact ok_root_1_10_0_b7_b31

private theorem ok_root_1_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.l T4_10.l T5_0.l suffix5337 = some suffix5344 := by decide +kernel

private theorem ok_root_1_10_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.l T5_0.r.l suffix5345 = some suffix5346 := by decide +kernel

private theorem ok_root_1_10_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.l T5_0.r.r suffix5346 = some suffix5347 := by decide +kernel

private theorem ok_root_1_10_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.r T5_0.r.l suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_1_10_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.r T5_0.r.r suffix5348 = some suffix5349 := by decide +kernel

private theorem ok_root_1_10_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.l T5_0.r.l suffix5349 = some suffix5382 := by decide +kernel

private theorem ok_root_1_10_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.l T5_0.r.r suffix5382 = some suffix5415 := by decide +kernel

private theorem ok_root_1_10_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.r T5_0.r.l suffix5415 = some suffix5448 := by decide +kernel

private theorem ok_root_1_10_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.r T5_0.r.r suffix5448 = some suffix5481 := by decide +kernel

private theorem ok_root_1_10_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.l T5_0.r.l suffix5481 = some suffix5482 := by decide +kernel

private theorem ok_root_1_10_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.l T5_0.r.r suffix5482 = some suffix5483 := by decide +kernel

private theorem ok_root_1_10_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.r T5_0.r.l suffix5483 = some suffix5484 := by decide +kernel

private theorem ok_root_1_10_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.r T5_0.r.r suffix5484 = some suffix5485 := by decide +kernel

private theorem ok_root_1_10_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.l T5_0.r.l suffix5485 = some suffix5486 := by decide +kernel

private theorem ok_root_1_10_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.l T5_0.r.r suffix5486 = some suffix5517 := by decide +kernel

private theorem ok_root_1_10_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.r T5_0.r.l suffix5517 = some suffix5518 := by decide +kernel

private theorem ok_root_1_10_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.r T5_0.r.r suffix5518 = some suffix5551 := by decide +kernel

private theorem ok_root_1_10_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.l T5_0.r.l suffix5551 = some suffix5552 := by decide +kernel

private theorem ok_root_1_10_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.l T5_0.r.r suffix5552 = some suffix5553 := by decide +kernel

private theorem ok_root_1_10_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.r T5_0.r.l suffix5553 = some suffix5554 := by decide +kernel

private theorem ok_root_1_10_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.r T5_0.r.r suffix5554 = some suffix5555 := by decide +kernel

private theorem ok_root_1_10_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.l T5_0.r.l suffix5555 = some suffix5586 := by decide +kernel

private theorem ok_root_1_10_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.l T5_0.r.r suffix5586 = some suffix5619 := by decide +kernel

private theorem ok_root_1_10_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.r T5_0.r.l suffix5619 = some suffix5647 := by decide +kernel

private theorem ok_root_1_10_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.r T5_0.r.r suffix5647 = some suffix5680 := by decide +kernel

private theorem ok_root_1_10_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.l T5_0.r.l suffix5680 = some suffix5680 := by decide +kernel

private theorem ok_root_1_10_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.l T5_0.r.r suffix5680 = some suffix5681 := by decide +kernel

private theorem ok_root_1_10_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.r T5_0.r.l suffix5681 = some suffix5681 := by decide +kernel

private theorem ok_root_1_10_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.r T5_0.r.r suffix5681 = some suffix5682 := by decide +kernel

private theorem ok_root_1_10_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.l T5_0.r.l suffix5682 = some suffix5683 := by decide +kernel

private theorem ok_root_1_10_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.l T5_0.r.r suffix5683 = some suffix5713 := by decide +kernel

private theorem ok_root_1_10_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.r T5_0.r.l suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_1_10_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.r T5_0.r.r suffix5714 = some suffix5745 := by decide +kernel

private theorem ok_root_1_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.l T4_10.l T5_0.r suffix5344 = some suffix5745 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.l T4_10.l T5_0.r suffix5345 = some suffix5745
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5551)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_1_10_0_b9_b0
            · exact ok_root_1_10_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_1_10_0_b9_b2
            · exact ok_root_1_10_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5382)
            · exact ok_root_1_10_0_b9_b4
            · exact ok_root_1_10_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5448)
            · exact ok_root_1_10_0_b9_b6
            · exact ok_root_1_10_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
            · exact ok_root_1_10_0_b9_b8
            · exact ok_root_1_10_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
            · exact ok_root_1_10_0_b9_b10
            · exact ok_root_1_10_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
            · exact ok_root_1_10_0_b9_b12
            · exact ok_root_1_10_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5518)
            · exact ok_root_1_10_0_b9_b14
            · exact ok_root_1_10_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5552)
            · exact ok_root_1_10_0_b9_b16
            · exact ok_root_1_10_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5554)
            · exact ok_root_1_10_0_b9_b18
            · exact ok_root_1_10_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5586)
            · exact ok_root_1_10_0_b9_b20
            · exact ok_root_1_10_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
            · exact ok_root_1_10_0_b9_b22
            · exact ok_root_1_10_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5680)
            · exact ok_root_1_10_0_b9_b24
            · exact ok_root_1_10_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5681)
            · exact ok_root_1_10_0_b9_b26
            · exact ok_root_1_10_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5683)
            · exact ok_root_1_10_0_b9_b28
            · exact ok_root_1_10_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
            · exact ok_root_1_10_0_b9_b30
            · exact ok_root_1_10_0_b9_b31

private theorem ok_root_1_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.l T4_10.r T5_0.l suffix5745 = some suffix5746 := by decide +kernel

private theorem ok_root_1_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.l T4_10.r T5_0.r suffix5746 = some suffix5895 := by decide +kernel

private theorem ok_root_1_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.r T4_10.l T5_0.l suffix5895 = some suffix5904 := by decide +kernel

private theorem ok_root_1_10_0_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix5905 = some suffix5938 := by decide +kernel

private theorem ok_root_1_10_0_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix5938 = some suffix5971 := by decide +kernel

private theorem ok_root_1_10_0_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix5971 = some suffix6004 := by decide +kernel

private theorem ok_root_1_10_0_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix6004 = some suffix6037 := by decide +kernel

private theorem ok_root_1_10_0_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix6037 = some suffix6038 := by decide +kernel

private theorem ok_root_1_10_0_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix6038 = some suffix6071 := by decide +kernel

private theorem ok_root_1_10_0_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix6071 = some suffix6072 := by decide +kernel

private theorem ok_root_1_10_0_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix6072 = some suffix6105 := by decide +kernel

private theorem ok_root_1_10_0_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix6105 = some suffix6106 := by decide +kernel

private theorem ok_root_1_10_0_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix6106 = some suffix6138 := by decide +kernel

private theorem ok_root_1_10_0_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix6138 = some suffix6139 := by decide +kernel

private theorem ok_root_1_10_0_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix6139 = some suffix6172 := by decide +kernel

private theorem ok_root_1_10_0_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix6172 = some suffix6173 := by decide +kernel

private theorem ok_root_1_10_0_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix6173 = some suffix6174 := by decide +kernel

private theorem ok_root_1_10_0_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix6174 = some suffix6175 := by decide +kernel

private theorem ok_root_1_10_0_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix6175 = some suffix6176 := by decide +kernel

private theorem ok_root_1_10_0_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix6176 = some suffix6209 := by decide +kernel

private theorem ok_root_1_10_0_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix6209 = some suffix6242 := by decide +kernel

private theorem ok_root_1_10_0_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix6242 = some suffix6275 := by decide +kernel

private theorem ok_root_1_10_0_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix6275 = some suffix6308 := by decide +kernel

private theorem ok_root_1_10_0_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix6308 = some suffix6336 := by decide +kernel

private theorem ok_root_1_10_0_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix6336 = some suffix6369 := by decide +kernel

private theorem ok_root_1_10_0_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix6369 = some suffix6399 := by decide +kernel

private theorem ok_root_1_10_0_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix6399 = some suffix6432 := by decide +kernel

private theorem ok_root_1_10_0_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix6432 = some suffix6433 := by decide +kernel

private theorem ok_root_1_10_0_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix6433 = some suffix6466 := by decide +kernel

private theorem ok_root_1_10_0_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix6466 = some suffix6467 := by decide +kernel

private theorem ok_root_1_10_0_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix6467 = some suffix6500 := by decide +kernel

private theorem ok_root_1_10_0_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix6500 = some suffix6501 := by decide +kernel

private theorem ok_root_1_10_0_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix6501 = some suffix6502 := by decide +kernel

private theorem ok_root_1_10_0_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix6502 = some suffix6503 := by decide +kernel

private theorem ok_root_1_10_0_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix6503 = some suffix6504 := by decide +kernel

private theorem ok_root_1_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.r T4_10.l T5_0.r suffix5904 = some suffix6504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.r T4_10.l T5_0.r suffix5905 = some suffix6504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6176)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
            · exact ok_root_1_10_0_b13_b0
            · exact ok_root_1_10_0_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6004)
            · exact ok_root_1_10_0_b13_b2
            · exact ok_root_1_10_0_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_1_10_0_b13_b4
            · exact ok_root_1_10_0_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_1_10_0_b13_b6
            · exact ok_root_1_10_0_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_1_10_0_b13_b8
            · exact ok_root_1_10_0_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
            · exact ok_root_1_10_0_b13_b10
            · exact ok_root_1_10_0_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
            · exact ok_root_1_10_0_b13_b12
            · exact ok_root_1_10_0_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6175)
            · exact ok_root_1_10_0_b13_b14
            · exact ok_root_1_10_0_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
            · exact ok_root_1_10_0_b13_b16
            · exact ok_root_1_10_0_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
            · exact ok_root_1_10_0_b13_b18
            · exact ok_root_1_10_0_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_1_10_0_b13_b20
            · exact ok_root_1_10_0_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6399)
            · exact ok_root_1_10_0_b13_b22
            · exact ok_root_1_10_0_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6433)
            · exact ok_root_1_10_0_b13_b24
            · exact ok_root_1_10_0_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6467)
            · exact ok_root_1_10_0_b13_b26
            · exact ok_root_1_10_0_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6501)
            · exact ok_root_1_10_0_b13_b28
            · exact ok_root_1_10_0_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6503)
            · exact ok_root_1_10_0_b13_b30
            · exact ok_root_1_10_0_b13_b31

private theorem ok_root_1_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.l T2_8.r T3_1.r T4_10.r T5_0.l suffix6504 = some suffix6509 := by decide +kernel

private theorem ok_root_1_10_0_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.l T5_0.r.l suffix6510 = some suffix6539 := by decide +kernel

private theorem ok_root_1_10_0_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.l T5_0.r.r suffix6539 = some suffix6572 := by decide +kernel

private theorem ok_root_1_10_0_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.r T5_0.r.l suffix6572 = some suffix6573 := by decide +kernel

private theorem ok_root_1_10_0_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.r T5_0.r.r suffix6573 = some suffix6597 := by decide +kernel

private theorem ok_root_1_10_0_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.l T5_0.r.l suffix6597 = some suffix6598 := by decide +kernel

private theorem ok_root_1_10_0_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.l T5_0.r.r suffix6598 = some suffix6630 := by decide +kernel

private theorem ok_root_1_10_0_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.r T5_0.r.l suffix6630 = some suffix6631 := by decide +kernel

private theorem ok_root_1_10_0_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.r T5_0.r.r suffix6631 = some suffix6641 := by decide +kernel

private theorem ok_root_1_10_0_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.l T5_0.r.l suffix6641 = some suffix6642 := by decide +kernel

private theorem ok_root_1_10_0_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.l T5_0.r.r suffix6642 = some suffix6669 := by decide +kernel

private theorem ok_root_1_10_0_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.r T5_0.r.l suffix6669 = some suffix6670 := by decide +kernel

private theorem ok_root_1_10_0_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.r T5_0.r.r suffix6670 = some suffix6677 := by decide +kernel

private theorem ok_root_1_10_0_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.l T5_0.r.l suffix6677 = some suffix6678 := by decide +kernel

private theorem ok_root_1_10_0_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.l T5_0.r.r suffix6678 = some suffix6679 := by decide +kernel

private theorem ok_root_1_10_0_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.r T5_0.r.l suffix6679 = some suffix6679 := by decide +kernel

private theorem ok_root_1_10_0_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.r T5_0.r.r suffix6679 = some suffix6680 := by decide +kernel

private theorem ok_root_1_10_0_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.l T5_0.r.l suffix6680 = some suffix6703 := by decide +kernel

private theorem ok_root_1_10_0_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.l T5_0.r.r suffix6703 = some suffix6736 := by decide +kernel

private theorem ok_root_1_10_0_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.r T5_0.r.l suffix6736 = some suffix6737 := by decide +kernel

private theorem ok_root_1_10_0_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.r T5_0.r.r suffix6737 = some suffix6758 := by decide +kernel

private theorem ok_root_1_10_0_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.l T5_0.r.l suffix6758 = some suffix6759 := by decide +kernel

private theorem ok_root_1_10_0_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.l T5_0.r.r suffix6759 = some suffix6792 := by decide +kernel

private theorem ok_root_1_10_0_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.r T5_0.r.l suffix6792 = some suffix6793 := by decide +kernel

private theorem ok_root_1_10_0_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.r T5_0.r.r suffix6793 = some suffix6806 := by decide +kernel

private theorem ok_root_1_10_0_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.l T5_0.r.l suffix6806 = some suffix6807 := by decide +kernel

private theorem ok_root_1_10_0_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.l T5_0.r.r suffix6807 = some suffix6840 := by decide +kernel

private theorem ok_root_1_10_0_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.r T5_0.r.l suffix6840 = some suffix6841 := by decide +kernel

private theorem ok_root_1_10_0_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.r T5_0.r.r suffix6841 = some suffix6856 := by decide +kernel

private theorem ok_root_1_10_0_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.l T5_0.r.l suffix6856 = some suffix6857 := by decide +kernel

private theorem ok_root_1_10_0_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.l T5_0.r.r suffix6857 = some suffix6858 := by decide +kernel

private theorem ok_root_1_10_0_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.r T5_0.r.l suffix6858 = some suffix6859 := by decide +kernel

private theorem ok_root_1_10_0_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_0.r.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.r T5_0.r.r suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_1_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.l T2_8.r T3_1.r T4_10.r T5_0.r suffix6509 = some suffix6860 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.r T4_10.r T5_0.r suffix6510 = some suffix6860
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6680)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
            · exact ok_root_1_10_0_b15_b0
            · exact ok_root_1_10_0_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6573)
            · exact ok_root_1_10_0_b15_b2
            · exact ok_root_1_10_0_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_1_10_0_b15_b4
            · exact ok_root_1_10_0_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
            · exact ok_root_1_10_0_b15_b6
            · exact ok_root_1_10_0_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6677)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_1_10_0_b15_b8
            · exact ok_root_1_10_0_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6670)
            · exact ok_root_1_10_0_b15_b10
            · exact ok_root_1_10_0_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
            · exact ok_root_1_10_0_b15_b12
            · exact ok_root_1_10_0_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6679)
            · exact ok_root_1_10_0_b15_b14
            · exact ok_root_1_10_0_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6703)
            · exact ok_root_1_10_0_b15_b16
            · exact ok_root_1_10_0_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6737)
            · exact ok_root_1_10_0_b15_b18
            · exact ok_root_1_10_0_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6759)
            · exact ok_root_1_10_0_b15_b20
            · exact ok_root_1_10_0_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6793)
            · exact ok_root_1_10_0_b15_b22
            · exact ok_root_1_10_0_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_1_10_0_b15_b24
            · exact ok_root_1_10_0_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
            · exact ok_root_1_10_0_b15_b26
            · exact ok_root_1_10_0_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
            · exact ok_root_1_10_0_b15_b28
            · exact ok_root_1_10_0_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
            · exact ok_root_1_10_0_b15_b30
            · exact ok_root_1_10_0_b15_b31

private theorem ok_root_1_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.l T4_10.l T5_0.l suffix6860 = some suffix6863 := by decide +kernel

private theorem ok_root_1_10_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.l T4_10.l T5_0.r suffix6863 = some suffix6983 := by decide +kernel

private theorem ok_root_1_10_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.l T4_10.r T5_0.l suffix6983 = some suffix6983 := by decide +kernel

private theorem ok_root_1_10_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.l T4_10.r T5_0.r suffix6983 = some suffix6992 := by decide +kernel

private theorem ok_root_1_10_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.r T4_10.l T5_0.l suffix6992 = some suffix6999 := by decide +kernel

private theorem ok_root_1_10_0_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7000 = some suffix7019 := by decide +kernel

private theorem ok_root_1_10_0_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7019 = some suffix7044 := by decide +kernel

private theorem ok_root_1_10_0_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7044 = some suffix7045 := by decide +kernel

private theorem ok_root_1_10_0_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7045 = some suffix7046 := by decide +kernel

private theorem ok_root_1_10_0_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7046 = some suffix7047 := by decide +kernel

private theorem ok_root_1_10_0_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7047 = some suffix7048 := by decide +kernel

private theorem ok_root_1_10_0_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7048 = some suffix7049 := by decide +kernel

private theorem ok_root_1_10_0_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7049 = some suffix7050 := by decide +kernel

private theorem ok_root_1_10_0_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7050 = some suffix7075 := by decide +kernel

private theorem ok_root_1_10_0_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7075 = some suffix7108 := by decide +kernel

private theorem ok_root_1_10_0_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7108 = some suffix7129 := by decide +kernel

private theorem ok_root_1_10_0_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7129 = some suffix7162 := by decide +kernel

private theorem ok_root_1_10_0_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7162 = some suffix7183 := by decide +kernel

private theorem ok_root_1_10_0_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7183 = some suffix7216 := by decide +kernel

private theorem ok_root_1_10_0_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7216 = some suffix7231 := by decide +kernel

private theorem ok_root_1_10_0_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7231 = some suffix7263 := by decide +kernel

private theorem ok_root_1_10_0_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7263 = some suffix7264 := by decide +kernel

private theorem ok_root_1_10_0_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7264 = some suffix7265 := by decide +kernel

private theorem ok_root_1_10_0_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7265 = some suffix7265 := by decide +kernel

private theorem ok_root_1_10_0_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7265 = some suffix7265 := by decide +kernel

private theorem ok_root_1_10_0_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7265 = some suffix7265 := by decide +kernel

private theorem ok_root_1_10_0_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7265 = some suffix7266 := by decide +kernel

private theorem ok_root_1_10_0_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7266 = some suffix7266 := by decide +kernel

private theorem ok_root_1_10_0_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7266 = some suffix7266 := by decide +kernel

private theorem ok_root_1_10_0_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7266 = some suffix7267 := by decide +kernel

private theorem ok_root_1_10_0_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7267 = some suffix7268 := by decide +kernel

private theorem ok_root_1_10_0_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7268 = some suffix7269 := by decide +kernel

private theorem ok_root_1_10_0_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7269 = some suffix7270 := by decide +kernel

private theorem ok_root_1_10_0_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7270 = some suffix7271 := by decide +kernel

private theorem ok_root_1_10_0_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7271 = some suffix7272 := by decide +kernel

private theorem ok_root_1_10_0_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7272 = some suffix7273 := by decide +kernel

private theorem ok_root_1_10_0_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.l.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7273 = some suffix7274 := by decide +kernel

private theorem ok_root_1_10_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.r T4_10.l T5_0.r suffix6999 = some suffix7274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.l T3_1.r T4_10.l T5_0.r suffix7000 = some suffix7274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7019)
            · exact ok_root_1_10_0_b21_b0
            · exact ok_root_1_10_0_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
            · exact ok_root_1_10_0_b21_b2
            · exact ok_root_1_10_0_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_1_10_0_b21_b4
            · exact ok_root_1_10_0_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7049)
            · exact ok_root_1_10_0_b21_b6
            · exact ok_root_1_10_0_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_1_10_0_b21_b8
            · exact ok_root_1_10_0_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
            · exact ok_root_1_10_0_b21_b10
            · exact ok_root_1_10_0_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7183)
            · exact ok_root_1_10_0_b21_b12
            · exact ok_root_1_10_0_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7231)
            · exact ok_root_1_10_0_b21_b14
            · exact ok_root_1_10_0_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
            · exact ok_root_1_10_0_b21_b16
            · exact ok_root_1_10_0_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_1_10_0_b21_b18
            · exact ok_root_1_10_0_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_1_10_0_b21_b20
            · exact ok_root_1_10_0_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
            · exact ok_root_1_10_0_b21_b22
            · exact ok_root_1_10_0_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7267)
            · exact ok_root_1_10_0_b21_b24
            · exact ok_root_1_10_0_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7269)
            · exact ok_root_1_10_0_b21_b26
            · exact ok_root_1_10_0_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7271)
            · exact ok_root_1_10_0_b21_b28
            · exact ok_root_1_10_0_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7273)
            · exact ok_root_1_10_0_b21_b30
            · exact ok_root_1_10_0_b21_b31

private theorem ok_root_1_10_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.l T3_1.r T4_10.r T5_0.l suffix7274 = some suffix7275 := by decide +kernel

private theorem ok_root_1_10_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.l T3_1.r T4_10.r T5_0.r suffix7275 = some suffix7310 := by decide +kernel

private theorem ok_root_1_10_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_10.l T5_0.l suffix7310 = some suffix7311 := by decide +kernel

private theorem ok_root_1_10_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_10.l T5_0.r suffix7311 = some suffix7425 := by decide +kernel

private theorem ok_root_1_10_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.l suffix7425 = some suffix7425 := by decide +kernel

private theorem ok_root_1_10_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_0.r suffix7425 = some suffix7440 := by decide +kernel

private theorem ok_root_1_10_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.l suffix7440 = some suffix7441 := by decide +kernel

private theorem ok_root_1_10_0_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7442 = some suffix7462 := by decide +kernel

private theorem ok_root_1_10_0_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7462 = some suffix7495 := by decide +kernel

private theorem ok_root_1_10_0_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7495 = some suffix7514 := by decide +kernel

private theorem ok_root_1_10_0_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7514 = some suffix7547 := by decide +kernel

private theorem ok_root_1_10_0_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7547 = some suffix7548 := by decide +kernel

private theorem ok_root_1_10_0_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7548 = some suffix7580 := by decide +kernel

private theorem ok_root_1_10_0_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7580 = some suffix7581 := by decide +kernel

private theorem ok_root_1_10_0_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7581 = some suffix7614 := by decide +kernel

private theorem ok_root_1_10_0_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7614 = some suffix7615 := by decide +kernel

private theorem ok_root_1_10_0_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7615 = some suffix7642 := by decide +kernel

private theorem ok_root_1_10_0_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7642 = some suffix7643 := by decide +kernel

private theorem ok_root_1_10_0_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7643 = some suffix7674 := by decide +kernel

private theorem ok_root_1_10_0_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7674 = some suffix7675 := by decide +kernel

private theorem ok_root_1_10_0_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7675 = some suffix7676 := by decide +kernel

private theorem ok_root_1_10_0_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7676 = some suffix7677 := by decide +kernel

private theorem ok_root_1_10_0_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7677 = some suffix7678 := by decide +kernel

private theorem ok_root_1_10_0_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.l suffix7678 = some suffix7679 := by decide +kernel

private theorem ok_root_1_10_0_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_0.r.r suffix7679 = some suffix7700 := by decide +kernel

private theorem ok_root_1_10_0_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.l suffix7700 = some suffix7701 := by decide +kernel

private theorem ok_root_1_10_0_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_0.r.r suffix7701 = some suffix7718 := by decide +kernel

private theorem ok_root_1_10_0_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.l suffix7718 = some suffix7719 := by decide +kernel

private theorem ok_root_1_10_0_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_0.r.r suffix7719 = some suffix7720 := by decide +kernel

private theorem ok_root_1_10_0_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.l suffix7720 = some suffix7721 := by decide +kernel

private theorem ok_root_1_10_0_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_0.r.r suffix7721 = some suffix7722 := by decide +kernel

private theorem ok_root_1_10_0_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.l suffix7722 = some suffix7722 := by decide +kernel

private theorem ok_root_1_10_0_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_0.r.r suffix7722 = some suffix7723 := by decide +kernel

private theorem ok_root_1_10_0_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.l suffix7723 = some suffix7723 := by decide +kernel

private theorem ok_root_1_10_0_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_0.r.r suffix7723 = some suffix7724 := by decide +kernel

private theorem ok_root_1_10_0_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.l suffix7724 = some suffix7724 := by decide +kernel

private theorem ok_root_1_10_0_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_0.r.r suffix7724 = some suffix7725 := by decide +kernel

private theorem ok_root_1_10_0_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.l suffix7725 = some suffix7725 := by decide +kernel

private theorem ok_root_1_10_0_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_0.r.r suffix7725 = some suffix7726 := by decide +kernel

private theorem ok_root_1_10_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.r suffix7441 = some suffix7726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.r T3_1.r T4_10.l T5_0.r suffix7442 = some suffix7726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7678)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7614)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7462)
            · exact ok_root_1_10_0_b29_b0
            · exact ok_root_1_10_0_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7514)
            · exact ok_root_1_10_0_b29_b2
            · exact ok_root_1_10_0_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
            · exact ok_root_1_10_0_b29_b4
            · exact ok_root_1_10_0_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7581)
            · exact ok_root_1_10_0_b29_b6
            · exact ok_root_1_10_0_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7615)
            · exact ok_root_1_10_0_b29_b8
            · exact ok_root_1_10_0_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
            · exact ok_root_1_10_0_b29_b10
            · exact ok_root_1_10_0_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_1_10_0_b29_b12
            · exact ok_root_1_10_0_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7677)
            · exact ok_root_1_10_0_b29_b14
            · exact ok_root_1_10_0_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7679)
            · exact ok_root_1_10_0_b29_b16
            · exact ok_root_1_10_0_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7701)
            · exact ok_root_1_10_0_b29_b18
            · exact ok_root_1_10_0_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
            · exact ok_root_1_10_0_b29_b20
            · exact ok_root_1_10_0_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
            · exact ok_root_1_10_0_b29_b22
            · exact ok_root_1_10_0_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7723)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7722)
            · exact ok_root_1_10_0_b29_b24
            · exact ok_root_1_10_0_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7723)
            · exact ok_root_1_10_0_b29_b26
            · exact ok_root_1_10_0_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
            · exact ok_root_1_10_0_b29_b28
            · exact ok_root_1_10_0_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
            · exact ok_root_1_10_0_b29_b30
            · exact ok_root_1_10_0_b29_b31

private theorem ok_root_1_10_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.l suffix7726 = some suffix7727 := by decide +kernel

private theorem ok_root_1_10_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_0.r suffix7727 = some suffix7830 := by decide +kernel

private theorem ok_root_1_10_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_0.v) T1_7 T2_8 T3_1 T4_10 T5_0 suffix3137 = some suffix7830 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_10 T5_0 suffix3138 = some suffix7830
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
            · exact ok_root_1_10_0_b0
            · exact ok_root_1_10_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_1_10_0_b2
            · exact ok_root_1_10_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_1_10_0_b4
            · exact ok_root_1_10_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_1_10_0_b6
            · exact ok_root_1_10_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
            · exact ok_root_1_10_0_b8
            · exact ok_root_1_10_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_1_10_0_b10
            · exact ok_root_1_10_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_1_10_0_b12
            · exact ok_root_1_10_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
            · exact ok_root_1_10_0_b14
            · exact ok_root_1_10_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7310)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
            · exact ok_root_1_10_0_b16
            · exact ok_root_1_10_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_1_10_0_b18
            · exact ok_root_1_10_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6999)
            · exact ok_root_1_10_0_b20
            · exact ok_root_1_10_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_1_10_0_b22
            · exact ok_root_1_10_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7311)
            · exact ok_root_1_10_0_b24
            · exact ok_root_1_10_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_1_10_0_b26
            · exact ok_root_1_10_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7441)
            · exact ok_root_1_10_0_b28
            · exact ok_root_1_10_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7727)
            · exact ok_root_1_10_0_b30
            · exact ok_root_1_10_0_b31

private theorem ok_root_1_10_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.l suffix7831 = some suffix7988 := by decide +kernel

private theorem ok_root_1_10_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.l T5_1.r suffix7988 = some suffix7989 := by decide +kernel

private theorem ok_root_1_10_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.l suffix7989 = some suffix8070 := by decide +kernel

private theorem ok_root_1_10_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.l T4_10.r T5_1.r suffix8070 = some suffix8071 := by decide +kernel

private theorem ok_root_1_10_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix8072 = some suffix8073 := by decide +kernel

private theorem ok_root_1_10_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix8073 = some suffix8074 := by decide +kernel

private theorem ok_root_1_10_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix8074 = some suffix8075 := by decide +kernel

private theorem ok_root_1_10_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix8075 = some suffix8076 := by decide +kernel

private theorem ok_root_1_10_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix8076 = some suffix8077 := by decide +kernel

private theorem ok_root_1_10_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix8077 = some suffix8077 := by decide +kernel

private theorem ok_root_1_10_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix8077 = some suffix8078 := by decide +kernel

private theorem ok_root_1_10_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix8078 = some suffix8078 := by decide +kernel

private theorem ok_root_1_10_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix8078 = some suffix8111 := by decide +kernel

private theorem ok_root_1_10_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix8111 = some suffix8112 := by decide +kernel

private theorem ok_root_1_10_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix8112 = some suffix8145 := by decide +kernel

private theorem ok_root_1_10_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix8145 = some suffix8146 := by decide +kernel

private theorem ok_root_1_10_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix8146 = some suffix8171 := by decide +kernel

private theorem ok_root_1_10_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix8171 = some suffix8172 := by decide +kernel

private theorem ok_root_1_10_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix8172 = some suffix8203 := by decide +kernel

private theorem ok_root_1_10_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix8203 = some suffix8204 := by decide +kernel

private theorem ok_root_1_10_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.l suffix8204 = some suffix8205 := by decide +kernel

private theorem ok_root_1_10_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.l T5_1.l.r suffix8205 = some suffix8206 := by decide +kernel

private theorem ok_root_1_10_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.l suffix8206 = some suffix8207 := by decide +kernel

private theorem ok_root_1_10_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.l T4_10.l.r T5_1.l.r suffix8207 = some suffix8208 := by decide +kernel

private theorem ok_root_1_10_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.l suffix8208 = some suffix8209 := by decide +kernel

private theorem ok_root_1_10_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.l T5_1.l.r suffix8209 = some suffix8209 := by decide +kernel

private theorem ok_root_1_10_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.l suffix8209 = some suffix8210 := by decide +kernel

private theorem ok_root_1_10_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.l T3_1.r.r T4_10.l.r T5_1.l.r suffix8210 = some suffix8210 := by decide +kernel

private theorem ok_root_1_10_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.l suffix8210 = some suffix8243 := by decide +kernel

private theorem ok_root_1_10_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.l T5_1.l.r suffix8243 = some suffix8244 := by decide +kernel

private theorem ok_root_1_10_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.l suffix8244 = some suffix8277 := by decide +kernel

private theorem ok_root_1_10_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.r T3_1.r.l T4_10.l.r T5_1.l.r suffix8277 = some suffix8278 := by decide +kernel

private theorem ok_root_1_10_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.l suffix8278 = some suffix8311 := by decide +kernel

private theorem ok_root_1_10_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.l T5_1.l.r suffix8311 = some suffix8312 := by decide +kernel

private theorem ok_root_1_10_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.l suffix8312 = some suffix8345 := by decide +kernel

private theorem ok_root_1_10_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.l.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.l.r T3_1.r.r T4_10.l.r T5_1.l.r suffix8345 = some suffix8346 := by decide +kernel

private theorem ok_root_1_10_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_1.l suffix8071 = some suffix8346 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.l T3_1.r T4_10.l T5_1.l suffix8072 = some suffix8346
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8073)
            · exact ok_root_1_10_1_b4_b0
            · exact ok_root_1_10_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8075)
            · exact ok_root_1_10_1_b4_b2
            · exact ok_root_1_10_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8077)
            · exact ok_root_1_10_1_b4_b4
            · exact ok_root_1_10_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
            · exact ok_root_1_10_1_b4_b6
            · exact ok_root_1_10_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8111)
            · exact ok_root_1_10_1_b4_b8
            · exact ok_root_1_10_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8145)
            · exact ok_root_1_10_1_b4_b10
            · exact ok_root_1_10_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8172)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8171)
            · exact ok_root_1_10_1_b4_b12
            · exact ok_root_1_10_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
            · exact ok_root_1_10_1_b4_b14
            · exact ok_root_1_10_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8205)
            · exact ok_root_1_10_1_b4_b16
            · exact ok_root_1_10_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
            · exact ok_root_1_10_1_b4_b18
            · exact ok_root_1_10_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
            · exact ok_root_1_10_1_b4_b20
            · exact ok_root_1_10_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8210)
            · exact ok_root_1_10_1_b4_b22
            · exact ok_root_1_10_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
            · exact ok_root_1_10_1_b4_b24
            · exact ok_root_1_10_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8277)
            · exact ok_root_1_10_1_b4_b26
            · exact ok_root_1_10_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8311)
            · exact ok_root_1_10_1_b4_b28
            · exact ok_root_1_10_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8345)
            · exact ok_root_1_10_1_b4_b30
            · exact ok_root_1_10_1_b4_b31

private theorem ok_root_1_10_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.r T4_10.l T5_1.r suffix8346 = some suffix8347 := by decide +kernel

private theorem ok_root_1_10_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.l T3_1.r T4_10.r T5_1.l suffix8347 = some suffix8499 := by decide +kernel

private theorem ok_root_1_10_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.l T3_1.r T4_10.r T5_1.r suffix8499 = some suffix8500 := by decide +kernel

private theorem ok_root_1_10_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.l suffix8501 = some suffix8502 := by decide +kernel

private theorem ok_root_1_10_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.r suffix8502 = some suffix8503 := by decide +kernel

private theorem ok_root_1_10_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.l suffix8503 = some suffix8504 := by decide +kernel

private theorem ok_root_1_10_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.r suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_1_10_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.l suffix8505 = some suffix8538 := by decide +kernel

private theorem ok_root_1_10_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.r suffix8538 = some suffix8566 := by decide +kernel

private theorem ok_root_1_10_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.l suffix8566 = some suffix8599 := by decide +kernel

private theorem ok_root_1_10_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.r suffix8599 = some suffix8632 := by decide +kernel

private theorem ok_root_1_10_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.l suffix8632 = some suffix8633 := by decide +kernel

private theorem ok_root_1_10_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.r suffix8633 = some suffix8634 := by decide +kernel

private theorem ok_root_1_10_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.l suffix8634 = some suffix8635 := by decide +kernel

private theorem ok_root_1_10_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.r suffix8635 = some suffix8636 := by decide +kernel

private theorem ok_root_1_10_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.l suffix8636 = some suffix8666 := by decide +kernel

private theorem ok_root_1_10_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.r suffix8666 = some suffix8682 := by decide +kernel

private theorem ok_root_1_10_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.l suffix8682 = some suffix8715 := by decide +kernel

private theorem ok_root_1_10_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.r suffix8715 = some suffix8747 := by decide +kernel

private theorem ok_root_1_10_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.l suffix8747 = some suffix8748 := by decide +kernel

private theorem ok_root_1_10_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.r suffix8748 = some suffix8749 := by decide +kernel

private theorem ok_root_1_10_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.l suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_1_10_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.r suffix8750 = some suffix8751 := by decide +kernel

private theorem ok_root_1_10_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.l suffix8751 = some suffix8784 := by decide +kernel

private theorem ok_root_1_10_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.r suffix8784 = some suffix8817 := by decide +kernel

private theorem ok_root_1_10_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.l suffix8817 = some suffix8850 := by decide +kernel

private theorem ok_root_1_10_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.r suffix8850 = some suffix8883 := by decide +kernel

private theorem ok_root_1_10_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.l suffix8883 = some suffix8884 := by decide +kernel

private theorem ok_root_1_10_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.r suffix8884 = some suffix8885 := by decide +kernel

private theorem ok_root_1_10_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.l suffix8885 = some suffix8886 := by decide +kernel

private theorem ok_root_1_10_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.r suffix8886 = some suffix8887 := by decide +kernel

private theorem ok_root_1_10_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.l suffix8887 = some suffix8920 := by decide +kernel

private theorem ok_root_1_10_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.r suffix8920 = some suffix8949 := by decide +kernel

private theorem ok_root_1_10_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.l suffix8949 = some suffix8982 := by decide +kernel

private theorem ok_root_1_10_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.r suffix8982 = some suffix9015 := by decide +kernel

private theorem ok_root_1_10_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.l T4_10.l T5_1.l suffix8500 = some suffix9015 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.l T4_10.l T5_1.l suffix8501 = some suffix9015
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8747)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
            · exact ok_root_1_10_1_b8_b0
            · exact ok_root_1_10_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_1_10_1_b8_b2
            · exact ok_root_1_10_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_1_10_1_b8_b4
            · exact ok_root_1_10_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
            · exact ok_root_1_10_1_b8_b6
            · exact ok_root_1_10_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8633)
            · exact ok_root_1_10_1_b8_b8
            · exact ok_root_1_10_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8635)
            · exact ok_root_1_10_1_b8_b10
            · exact ok_root_1_10_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8666)
            · exact ok_root_1_10_1_b8_b12
            · exact ok_root_1_10_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_1_10_1_b8_b14
            · exact ok_root_1_10_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
            · exact ok_root_1_10_1_b8_b16
            · exact ok_root_1_10_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_1_10_1_b8_b18
            · exact ok_root_1_10_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8784)
            · exact ok_root_1_10_1_b8_b20
            · exact ok_root_1_10_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8850)
            · exact ok_root_1_10_1_b8_b22
            · exact ok_root_1_10_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8884)
            · exact ok_root_1_10_1_b8_b24
            · exact ok_root_1_10_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_1_10_1_b8_b26
            · exact ok_root_1_10_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8920)
            · exact ok_root_1_10_1_b8_b28
            · exact ok_root_1_10_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8982)
            · exact ok_root_1_10_1_b8_b30
            · exact ok_root_1_10_1_b8_b31

private theorem ok_root_1_10_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.l T4_10.l T5_1.r suffix9015 = some suffix9025 := by decide +kernel

private theorem ok_root_1_10_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.r.l T5_1.l.l suffix9026 = some suffix9027 := by decide +kernel

private theorem ok_root_1_10_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.r.l T5_1.l.r suffix9027 = some suffix9028 := by decide +kernel

private theorem ok_root_1_10_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.r.r T5_1.l.l suffix9028 = some suffix9029 := by decide +kernel

private theorem ok_root_1_10_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.l T4_10.r.r T5_1.l.r suffix9029 = some suffix9030 := by decide +kernel

private theorem ok_root_1_10_1_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.r.l T5_1.l.l suffix9030 = some suffix9063 := by decide +kernel

private theorem ok_root_1_10_1_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.r.l T5_1.l.r suffix9063 = some suffix9094 := by decide +kernel

private theorem ok_root_1_10_1_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.r.r T5_1.l.l suffix9094 = some suffix9119 := by decide +kernel

private theorem ok_root_1_10_1_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.l.r T4_10.r.r T5_1.l.r suffix9119 = some suffix9131 := by decide +kernel

private theorem ok_root_1_10_1_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.r.l T5_1.l.l suffix9131 = some suffix9132 := by decide +kernel

private theorem ok_root_1_10_1_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.r.l T5_1.l.r suffix9132 = some suffix9133 := by decide +kernel

private theorem ok_root_1_10_1_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.r.r T5_1.l.l suffix9133 = some suffix9134 := by decide +kernel

private theorem ok_root_1_10_1_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.l T4_10.r.r T5_1.l.r suffix9134 = some suffix9135 := by decide +kernel

private theorem ok_root_1_10_1_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.r.l T5_1.l.l suffix9135 = some suffix9168 := by decide +kernel

private theorem ok_root_1_10_1_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.r.l T5_1.l.r suffix9168 = some suffix9200 := by decide +kernel

private theorem ok_root_1_10_1_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.r.r T5_1.l.l suffix9200 = some suffix9224 := by decide +kernel

private theorem ok_root_1_10_1_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.l.r T4_10.r.r T5_1.l.r suffix9224 = some suffix9244 := by decide +kernel

private theorem ok_root_1_10_1_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.r.l T5_1.l.l suffix9244 = some suffix9245 := by decide +kernel

private theorem ok_root_1_10_1_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.r.l T5_1.l.r suffix9245 = some suffix9246 := by decide +kernel

private theorem ok_root_1_10_1_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.r.r T5_1.l.l suffix9246 = some suffix9247 := by decide +kernel

private theorem ok_root_1_10_1_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.l T4_10.r.r T5_1.l.r suffix9247 = some suffix9247 := by decide +kernel

private theorem ok_root_1_10_1_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.r.l T5_1.l.l suffix9247 = some suffix9280 := by decide +kernel

private theorem ok_root_1_10_1_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.r.l T5_1.l.r suffix9280 = some suffix9310 := by decide +kernel

private theorem ok_root_1_10_1_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.r.r T5_1.l.l suffix9310 = some suffix9328 := by decide +kernel

private theorem ok_root_1_10_1_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.l.r T4_10.r.r T5_1.l.r suffix9328 = some suffix9338 := by decide +kernel

private theorem ok_root_1_10_1_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.r.l T5_1.l.l suffix9338 = some suffix9339 := by decide +kernel

private theorem ok_root_1_10_1_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.r.l T5_1.l.r suffix9339 = some suffix9340 := by decide +kernel

private theorem ok_root_1_10_1_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.r.r T5_1.l.l suffix9340 = some suffix9341 := by decide +kernel

private theorem ok_root_1_10_1_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.l T4_10.r.r T5_1.l.r suffix9341 = some suffix9342 := by decide +kernel

private theorem ok_root_1_10_1_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.r.l T5_1.l.l suffix9342 = some suffix9375 := by decide +kernel

private theorem ok_root_1_10_1_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.r.l T5_1.l.r suffix9375 = some suffix9408 := by decide +kernel

private theorem ok_root_1_10_1_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.r.r T5_1.l.l suffix9408 = some suffix9430 := by decide +kernel

private theorem ok_root_1_10_1_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.l.r T4_10.r.r T5_1.l.r suffix9430 = some suffix9453 := by decide +kernel

private theorem ok_root_1_10_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.l T4_10.r T5_1.l suffix9025 = some suffix9453 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.l T4_10.r T5_1.l suffix9026 = some suffix9453
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9244)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9027)
            · exact ok_root_1_10_1_b10_b0
            · exact ok_root_1_10_1_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9029)
            · exact ok_root_1_10_1_b10_b2
            · exact ok_root_1_10_1_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9063)
            · exact ok_root_1_10_1_b10_b4
            · exact ok_root_1_10_1_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9119)
            · exact ok_root_1_10_1_b10_b6
            · exact ok_root_1_10_1_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9135)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
            · exact ok_root_1_10_1_b10_b8
            · exact ok_root_1_10_1_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9134)
            · exact ok_root_1_10_1_b10_b10
            · exact ok_root_1_10_1_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
            · exact ok_root_1_10_1_b10_b12
            · exact ok_root_1_10_1_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
            · exact ok_root_1_10_1_b10_b14
            · exact ok_root_1_10_1_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9245)
            · exact ok_root_1_10_1_b10_b16
            · exact ok_root_1_10_1_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9247)
            · exact ok_root_1_10_1_b10_b18
            · exact ok_root_1_10_1_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9280)
            · exact ok_root_1_10_1_b10_b20
            · exact ok_root_1_10_1_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9328)
            · exact ok_root_1_10_1_b10_b22
            · exact ok_root_1_10_1_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9339)
            · exact ok_root_1_10_1_b10_b24
            · exact ok_root_1_10_1_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9341)
            · exact ok_root_1_10_1_b10_b26
            · exact ok_root_1_10_1_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
            · exact ok_root_1_10_1_b10_b28
            · exact ok_root_1_10_1_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
            · exact ok_root_1_10_1_b10_b30
            · exact ok_root_1_10_1_b10_b31

private theorem ok_root_1_10_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.l T4_10.r T5_1.r suffix9453 = some suffix9463 := by decide +kernel

private theorem ok_root_1_10_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.l suffix9464 = some suffix9497 := by decide +kernel

private theorem ok_root_1_10_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.r suffix9497 = some suffix9525 := by decide +kernel

private theorem ok_root_1_10_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.l suffix9525 = some suffix9558 := by decide +kernel

private theorem ok_root_1_10_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.r suffix9558 = some suffix9591 := by decide +kernel

private theorem ok_root_1_10_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.l suffix9591 = some suffix9622 := by decide +kernel

private theorem ok_root_1_10_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.r suffix9622 = some suffix9623 := by decide +kernel

private theorem ok_root_1_10_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.l suffix9623 = some suffix9656 := by decide +kernel

private theorem ok_root_1_10_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.r suffix9656 = some suffix9680 := by decide +kernel

private theorem ok_root_1_10_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.l suffix9680 = some suffix9713 := by decide +kernel

private theorem ok_root_1_10_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.r suffix9713 = some suffix9737 := by decide +kernel

private theorem ok_root_1_10_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.l suffix9737 = some suffix9770 := by decide +kernel

private theorem ok_root_1_10_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.r suffix9770 = some suffix9803 := by decide +kernel

private theorem ok_root_1_10_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.l suffix9803 = some suffix9826 := by decide +kernel

private theorem ok_root_1_10_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.r suffix9826 = some suffix9836 := by decide +kernel

private theorem ok_root_1_10_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.l suffix9836 = some suffix9869 := by decide +kernel

private theorem ok_root_1_10_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.r suffix9869 = some suffix9889 := by decide +kernel

private theorem ok_root_1_10_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.l suffix9889 = some suffix9922 := by decide +kernel

private theorem ok_root_1_10_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.r suffix9922 = some suffix9955 := by decide +kernel

private theorem ok_root_1_10_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.l suffix9955 = some suffix9988 := by decide +kernel

private theorem ok_root_1_10_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.r suffix9988 = some suffix10021 := by decide +kernel

private theorem ok_root_1_10_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.l suffix10021 = some suffix10054 := by decide +kernel

private theorem ok_root_1_10_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.r suffix10054 = some suffix10083 := by decide +kernel

private theorem ok_root_1_10_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.l suffix10083 = some suffix10116 := by decide +kernel

private theorem ok_root_1_10_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.r suffix10116 = some suffix10149 := by decide +kernel

private theorem ok_root_1_10_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.l suffix10149 = some suffix10182 := by decide +kernel

private theorem ok_root_1_10_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.r suffix10182 = some suffix10215 := by decide +kernel

private theorem ok_root_1_10_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.l suffix10215 = some suffix10248 := by decide +kernel

private theorem ok_root_1_10_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.r suffix10248 = some suffix10281 := by decide +kernel

private theorem ok_root_1_10_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.l suffix10281 = some suffix10314 := by decide +kernel

private theorem ok_root_1_10_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.r suffix10314 = some suffix10343 := by decide +kernel

private theorem ok_root_1_10_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.l suffix10343 = some suffix10376 := by decide +kernel

private theorem ok_root_1_10_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.r suffix10376 = some suffix10409 := by decide +kernel

private theorem ok_root_1_10_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.r T4_10.l T5_1.l suffix9463 = some suffix10409 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.r T4_10.l T5_1.l suffix9464 = some suffix10409
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9889)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9497)
            · exact ok_root_1_10_1_b12_b0
            · exact ok_root_1_10_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9558)
            · exact ok_root_1_10_1_b12_b2
            · exact ok_root_1_10_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9622)
            · exact ok_root_1_10_1_b12_b4
            · exact ok_root_1_10_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9656)
            · exact ok_root_1_10_1_b12_b6
            · exact ok_root_1_10_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9713)
            · exact ok_root_1_10_1_b12_b8
            · exact ok_root_1_10_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9770)
            · exact ok_root_1_10_1_b12_b10
            · exact ok_root_1_10_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9826)
            · exact ok_root_1_10_1_b12_b12
            · exact ok_root_1_10_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
            · exact ok_root_1_10_1_b12_b14
            · exact ok_root_1_10_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10149)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9922)
            · exact ok_root_1_10_1_b12_b16
            · exact ok_root_1_10_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9988)
            · exact ok_root_1_10_1_b12_b18
            · exact ok_root_1_10_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10054)
            · exact ok_root_1_10_1_b12_b20
            · exact ok_root_1_10_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10116)
            · exact ok_root_1_10_1_b12_b22
            · exact ok_root_1_10_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
            · exact ok_root_1_10_1_b12_b24
            · exact ok_root_1_10_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
            · exact ok_root_1_10_1_b12_b26
            · exact ok_root_1_10_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_1_10_1_b12_b28
            · exact ok_root_1_10_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10376)
            · exact ok_root_1_10_1_b12_b30
            · exact ok_root_1_10_1_b12_b31

private theorem ok_root_1_10_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.r T4_10.l T5_1.r suffix10409 = some suffix10480 := by decide +kernel

private theorem ok_root_1_10_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.l suffix10481 = some suffix10514 := by decide +kernel

private theorem ok_root_1_10_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.r suffix10514 = some suffix10547 := by decide +kernel

private theorem ok_root_1_10_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.l suffix10547 = some suffix10580 := by decide +kernel

private theorem ok_root_1_10_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.r suffix10580 = some suffix10603 := by decide +kernel

private theorem ok_root_1_10_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.l suffix10603 = some suffix10636 := by decide +kernel

private theorem ok_root_1_10_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.r suffix10636 = some suffix10660 := by decide +kernel

private theorem ok_root_1_10_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.l suffix10660 = some suffix10677 := by decide +kernel

private theorem ok_root_1_10_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.r suffix10677 = some suffix10678 := by decide +kernel

private theorem ok_root_1_10_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.l suffix10678 = some suffix10711 := by decide +kernel

private theorem ok_root_1_10_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.r suffix10711 = some suffix10744 := by decide +kernel

private theorem ok_root_1_10_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.l suffix10744 = some suffix10774 := by decide +kernel

private theorem ok_root_1_10_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.r suffix10774 = some suffix10803 := by decide +kernel

private theorem ok_root_1_10_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.l suffix10803 = some suffix10835 := by decide +kernel

private theorem ok_root_1_10_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.r suffix10835 = some suffix10863 := by decide +kernel

private theorem ok_root_1_10_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.l suffix10863 = some suffix10880 := by decide +kernel

private theorem ok_root_1_10_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.r suffix10880 = some suffix10897 := by decide +kernel

private theorem ok_root_1_10_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.l suffix10897 = some suffix10930 := by decide +kernel

private theorem ok_root_1_10_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.r suffix10930 = some suffix10963 := by decide +kernel

private theorem ok_root_1_10_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.l suffix10963 = some suffix10995 := by decide +kernel

private theorem ok_root_1_10_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.r suffix10995 = some suffix11021 := by decide +kernel

private theorem ok_root_1_10_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.l suffix11021 = some suffix11054 := by decide +kernel

private theorem ok_root_1_10_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.r suffix11054 = some suffix11087 := by decide +kernel

private theorem ok_root_1_10_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.l suffix11087 = some suffix11114 := by decide +kernel

private theorem ok_root_1_10_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.r suffix11114 = some suffix11135 := by decide +kernel

private theorem ok_root_1_10_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.l suffix11135 = some suffix11168 := by decide +kernel

private theorem ok_root_1_10_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.r suffix11168 = some suffix11201 := by decide +kernel

private theorem ok_root_1_10_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.l suffix11201 = some suffix11234 := by decide +kernel

private theorem ok_root_1_10_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.r suffix11234 = some suffix11267 := by decide +kernel

private theorem ok_root_1_10_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.l suffix11267 = some suffix11300 := by decide +kernel

private theorem ok_root_1_10_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.r suffix11300 = some suffix11333 := by decide +kernel

private theorem ok_root_1_10_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.l suffix11333 = some suffix11365 := by decide +kernel

private theorem ok_root_1_10_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.r suffix11365 = some suffix11398 := by decide +kernel

private theorem ok_root_1_10_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.l T2_8.r T3_1.r T4_10.r T5_1.l suffix10480 = some suffix11398 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_8.r T3_1.r T4_10.r T5_1.l suffix10481 = some suffix11398
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
            · exact ok_root_1_10_1_b14_b0
            · exact ok_root_1_10_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10580)
            · exact ok_root_1_10_1_b14_b2
            · exact ok_root_1_10_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
            · exact ok_root_1_10_1_b14_b4
            · exact ok_root_1_10_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10677)
            · exact ok_root_1_10_1_b14_b6
            · exact ok_root_1_10_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10744)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10711)
            · exact ok_root_1_10_1_b14_b8
            · exact ok_root_1_10_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10774)
            · exact ok_root_1_10_1_b14_b10
            · exact ok_root_1_10_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10835)
            · exact ok_root_1_10_1_b14_b12
            · exact ok_root_1_10_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10880)
            · exact ok_root_1_10_1_b14_b14
            · exact ok_root_1_10_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10930)
            · exact ok_root_1_10_1_b14_b16
            · exact ok_root_1_10_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
            · exact ok_root_1_10_1_b14_b18
            · exact ok_root_1_10_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
            · exact ok_root_1_10_1_b14_b20
            · exact ok_root_1_10_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
            · exact ok_root_1_10_1_b14_b22
            · exact ok_root_1_10_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11168)
            · exact ok_root_1_10_1_b14_b24
            · exact ok_root_1_10_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11234)
            · exact ok_root_1_10_1_b14_b26
            · exact ok_root_1_10_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
            · exact ok_root_1_10_1_b14_b28
            · exact ok_root_1_10_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11365)
            · exact ok_root_1_10_1_b14_b30
            · exact ok_root_1_10_1_b14_b31

private theorem ok_root_1_10_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.l T2_8.r T3_1.r T4_10.r T5_1.r suffix11398 = some suffix11500 := by decide +kernel

private theorem ok_root_1_10_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.l T4_10.l T5_1.l suffix11500 = some suffix11572 := by decide +kernel

private theorem ok_root_1_10_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.l T4_10.l T5_1.r suffix11572 = some suffix11573 := by decide +kernel

private theorem ok_root_1_10_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.l T4_10.r T5_1.l suffix11573 = some suffix11576 := by decide +kernel

private theorem ok_root_1_10_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.l T4_10.r T5_1.r suffix11576 = some suffix11576 := by decide +kernel

private theorem ok_root_1_10_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.r T4_10.l T5_1.l suffix11576 = some suffix11749 := by decide +kernel

private theorem ok_root_1_10_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.r T4_10.l T5_1.r suffix11749 = some suffix11752 := by decide +kernel

private theorem ok_root_1_10_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_8.l T3_1.r T4_10.r T5_1.l suffix11752 = some suffix11784 := by decide +kernel

private theorem ok_root_1_10_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.l T3_1.r T4_10.r T5_1.r suffix11784 = some suffix11785 := by decide +kernel

private theorem ok_root_1_10_1_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.l suffix11786 = some suffix11787 := by decide +kernel

private theorem ok_root_1_10_1_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.r suffix11787 = some suffix11788 := by decide +kernel

private theorem ok_root_1_10_1_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.l suffix11788 = some suffix11789 := by decide +kernel

private theorem ok_root_1_10_1_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.r suffix11789 = some suffix11790 := by decide +kernel

private theorem ok_root_1_10_1_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.l suffix11790 = some suffix11823 := by decide +kernel

private theorem ok_root_1_10_1_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.r suffix11823 = some suffix11854 := by decide +kernel

private theorem ok_root_1_10_1_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.l suffix11854 = some suffix11887 := by decide +kernel

private theorem ok_root_1_10_1_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.r suffix11887 = some suffix11918 := by decide +kernel

private theorem ok_root_1_10_1_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.l suffix11918 = some suffix11919 := by decide +kernel

private theorem ok_root_1_10_1_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.r suffix11919 = some suffix11920 := by decide +kernel

private theorem ok_root_1_10_1_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.l suffix11920 = some suffix11921 := by decide +kernel

private theorem ok_root_1_10_1_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.r suffix11921 = some suffix11922 := by decide +kernel

private theorem ok_root_1_10_1_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.l suffix11922 = some suffix11954 := by decide +kernel

private theorem ok_root_1_10_1_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.r suffix11954 = some suffix11986 := by decide +kernel

private theorem ok_root_1_10_1_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.l suffix11986 = some suffix12017 := by decide +kernel

private theorem ok_root_1_10_1_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.r suffix12017 = some suffix12050 := by decide +kernel

private theorem ok_root_1_10_1_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.l suffix12050 = some suffix12051 := by decide +kernel

private theorem ok_root_1_10_1_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.l.l T4_10.l.l T5_1.l.r suffix12051 = some suffix12051 := by decide +kernel

private theorem ok_root_1_10_1_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.l suffix12051 = some suffix12051 := by decide +kernel

private theorem ok_root_1_10_1_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.l.l T4_10.l.r T5_1.l.r suffix12051 = some suffix12051 := by decide +kernel

private theorem ok_root_1_10_1_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.l suffix12051 = some suffix12052 := by decide +kernel

private theorem ok_root_1_10_1_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.l.r T4_10.l.l T5_1.l.r suffix12052 = some suffix12063 := by decide +kernel

private theorem ok_root_1_10_1_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.l suffix12063 = some suffix12064 := by decide +kernel

private theorem ok_root_1_10_1_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.l.r T4_10.l.r T5_1.l.r suffix12064 = some suffix12065 := by decide +kernel

private theorem ok_root_1_10_1_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.l suffix12065 = some suffix12065 := by decide +kernel

private theorem ok_root_1_10_1_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.l.l T4_10.l.l T5_1.l.r suffix12065 = some suffix12065 := by decide +kernel

private theorem ok_root_1_10_1_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.l suffix12065 = some suffix12065 := by decide +kernel

private theorem ok_root_1_10_1_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.l.l T4_10.l.r T5_1.l.r suffix12065 = some suffix12065 := by decide +kernel

private theorem ok_root_1_10_1_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.l suffix12065 = some suffix12075 := by decide +kernel

private theorem ok_root_1_10_1_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.l.r T4_10.l.l T5_1.l.r suffix12075 = some suffix12076 := by decide +kernel

private theorem ok_root_1_10_1_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.l suffix12076 = some suffix12085 := by decide +kernel

private theorem ok_root_1_10_1_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.l.r T4_10.l.r T5_1.l.r suffix12085 = some suffix12086 := by decide +kernel

private theorem ok_root_1_10_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.l T4_10.l T5_1.l suffix11785 = some suffix12086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.r T3_1.l T4_10.l T5_1.l suffix11786 = some suffix12086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12050)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11918)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11788)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11787)
            · exact ok_root_1_10_1_b24_b0
            · exact ok_root_1_10_1_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11789)
            · exact ok_root_1_10_1_b24_b2
            · exact ok_root_1_10_1_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11823)
            · exact ok_root_1_10_1_b24_b4
            · exact ok_root_1_10_1_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
            · exact ok_root_1_10_1_b24_b6
            · exact ok_root_1_10_1_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11919)
            · exact ok_root_1_10_1_b24_b8
            · exact ok_root_1_10_1_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11921)
            · exact ok_root_1_10_1_b24_b10
            · exact ok_root_1_10_1_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11954)
            · exact ok_root_1_10_1_b24_b12
            · exact ok_root_1_10_1_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12017)
            · exact ok_root_1_10_1_b24_b14
            · exact ok_root_1_10_1_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
            · exact ok_root_1_10_1_b24_b16
            · exact ok_root_1_10_1_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12051)
            · exact ok_root_1_10_1_b24_b18
            · exact ok_root_1_10_1_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12052)
            · exact ok_root_1_10_1_b24_b20
            · exact ok_root_1_10_1_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12064)
            · exact ok_root_1_10_1_b24_b22
            · exact ok_root_1_10_1_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
            · exact ok_root_1_10_1_b24_b24
            · exact ok_root_1_10_1_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12065)
            · exact ok_root_1_10_1_b24_b26
            · exact ok_root_1_10_1_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12075)
            · exact ok_root_1_10_1_b24_b28
            · exact ok_root_1_10_1_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12085)
            · exact ok_root_1_10_1_b24_b30
            · exact ok_root_1_10_1_b24_b31

private theorem ok_root_1_10_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.l T4_10.l T5_1.r suffix12086 = some suffix12095 := by decide +kernel

private theorem ok_root_1_10_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_1.l suffix12095 = some suffix12213 := by decide +kernel

private theorem ok_root_1_10_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.l T4_10.r T5_1.r suffix12213 = some suffix12218 := by decide +kernel

private theorem ok_root_1_10_1_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.l suffix12219 = some suffix12252 := by decide +kernel

private theorem ok_root_1_10_1_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.r suffix12252 = some suffix12285 := by decide +kernel

private theorem ok_root_1_10_1_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.l suffix12285 = some suffix12318 := by decide +kernel

private theorem ok_root_1_10_1_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.r suffix12318 = some suffix12351 := by decide +kernel

private theorem ok_root_1_10_1_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.l suffix12351 = some suffix12384 := by decide +kernel

private theorem ok_root_1_10_1_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.r suffix12384 = some suffix12417 := by decide +kernel

private theorem ok_root_1_10_1_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.l suffix12417 = some suffix12450 := by decide +kernel

private theorem ok_root_1_10_1_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.r suffix12450 = some suffix12483 := by decide +kernel

private theorem ok_root_1_10_1_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.l suffix12483 = some suffix12516 := by decide +kernel

private theorem ok_root_1_10_1_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.r suffix12516 = some suffix12549 := by decide +kernel

private theorem ok_root_1_10_1_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.l suffix12549 = some suffix12582 := by decide +kernel

private theorem ok_root_1_10_1_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.r suffix12582 = some suffix12615 := by decide +kernel

private theorem ok_root_1_10_1_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.l suffix12615 = some suffix12647 := by decide +kernel

private theorem ok_root_1_10_1_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.r suffix12647 = some suffix12680 := by decide +kernel

private theorem ok_root_1_10_1_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.l suffix12680 = some suffix12713 := by decide +kernel

private theorem ok_root_1_10_1_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.r suffix12713 = some suffix12746 := by decide +kernel

private theorem ok_root_1_10_1_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.l suffix12746 = some suffix12779 := by decide +kernel

private theorem ok_root_1_10_1_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.l T5_1.l.r suffix12779 = some suffix12809 := by decide +kernel

private theorem ok_root_1_10_1_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.l suffix12809 = some suffix12841 := by decide +kernel

private theorem ok_root_1_10_1_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.l.r T5_1.l.r suffix12841 = some suffix12871 := by decide +kernel

private theorem ok_root_1_10_1_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.l suffix12871 = some suffix12872 := by decide +kernel

private theorem ok_root_1_10_1_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.l T5_1.l.r suffix12872 = some suffix12873 := by decide +kernel

private theorem ok_root_1_10_1_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.l suffix12873 = some suffix12906 := by decide +kernel

private theorem ok_root_1_10_1_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.l.r T5_1.l.r suffix12906 = some suffix12907 := by decide +kernel

private theorem ok_root_1_10_1_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.l suffix12907 = some suffix12934 := by decide +kernel

private theorem ok_root_1_10_1_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.l T5_1.l.r suffix12934 = some suffix12967 := by decide +kernel

private theorem ok_root_1_10_1_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.l suffix12967 = some suffix12998 := by decide +kernel

private theorem ok_root_1_10_1_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.l.r T5_1.l.r suffix12998 = some suffix13031 := by decide +kernel

private theorem ok_root_1_10_1_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.l suffix13031 = some suffix13045 := by decide +kernel

private theorem ok_root_1_10_1_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.l T5_1.l.r suffix13045 = some suffix13071 := by decide +kernel

private theorem ok_root_1_10_1_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.l suffix13071 = some suffix13103 := by decide +kernel

private theorem ok_root_1_10_1_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.l.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.l.r T5_1.l.r suffix13103 = some suffix13136 := by decide +kernel

private theorem ok_root_1_10_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_1.l suffix12218 = some suffix13136 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.r T3_1.r T4_10.l T5_1.l suffix12219 = some suffix13136
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12746)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12483)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12252)
            · exact ok_root_1_10_1_b28_b0
            · exact ok_root_1_10_1_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12318)
            · exact ok_root_1_10_1_b28_b2
            · exact ok_root_1_10_1_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12384)
            · exact ok_root_1_10_1_b28_b4
            · exact ok_root_1_10_1_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12450)
            · exact ok_root_1_10_1_b28_b6
            · exact ok_root_1_10_1_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12516)
            · exact ok_root_1_10_1_b28_b8
            · exact ok_root_1_10_1_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12582)
            · exact ok_root_1_10_1_b28_b10
            · exact ok_root_1_10_1_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12647)
            · exact ok_root_1_10_1_b28_b12
            · exact ok_root_1_10_1_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12713)
            · exact ok_root_1_10_1_b28_b14
            · exact ok_root_1_10_1_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12779)
            · exact ok_root_1_10_1_b28_b16
            · exact ok_root_1_10_1_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12841)
            · exact ok_root_1_10_1_b28_b18
            · exact ok_root_1_10_1_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12872)
            · exact ok_root_1_10_1_b28_b20
            · exact ok_root_1_10_1_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12906)
            · exact ok_root_1_10_1_b28_b22
            · exact ok_root_1_10_1_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12934)
            · exact ok_root_1_10_1_b28_b24
            · exact ok_root_1_10_1_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12998)
            · exact ok_root_1_10_1_b28_b26
            · exact ok_root_1_10_1_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13045)
            · exact ok_root_1_10_1_b28_b28
            · exact ok_root_1_10_1_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
            · exact ok_root_1_10_1_b28_b30
            · exact ok_root_1_10_1_b28_b31

private theorem ok_root_1_10_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_10.l T5_1.r suffix13136 = some suffix13280 := by decide +kernel

private theorem ok_root_1_10_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.l suffix13281 = some suffix13314 := by decide +kernel

private theorem ok_root_1_10_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.r suffix13314 = some suffix13344 := by decide +kernel

private theorem ok_root_1_10_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.l suffix13344 = some suffix13362 := by decide +kernel

private theorem ok_root_1_10_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.r suffix13362 = some suffix13373 := by decide +kernel

private theorem ok_root_1_10_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.l suffix13373 = some suffix13406 := by decide +kernel

private theorem ok_root_1_10_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.r suffix13406 = some suffix13439 := by decide +kernel

private theorem ok_root_1_10_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.l suffix13439 = some suffix13456 := by decide +kernel

private theorem ok_root_1_10_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.r suffix13456 = some suffix13457 := by decide +kernel

private theorem ok_root_1_10_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.l suffix13457 = some suffix13490 := by decide +kernel

private theorem ok_root_1_10_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.r suffix13490 = some suffix13523 := by decide +kernel

private theorem ok_root_1_10_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.l suffix13523 = some suffix13549 := by decide +kernel

private theorem ok_root_1_10_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.r suffix13549 = some suffix13579 := by decide +kernel

private theorem ok_root_1_10_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.l suffix13579 = some suffix13612 := by decide +kernel

private theorem ok_root_1_10_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.r suffix13612 = some suffix13645 := by decide +kernel

private theorem ok_root_1_10_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.l suffix13645 = some suffix13674 := by decide +kernel

private theorem ok_root_1_10_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.l T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.r suffix13674 = some suffix13707 := by decide +kernel

private theorem ok_root_1_10_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.l suffix13707 = some suffix13726 := by decide +kernel

private theorem ok_root_1_10_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.r.l T5_1.l.r suffix13726 = some suffix13742 := by decide +kernel

private theorem ok_root_1_10_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.l suffix13742 = some suffix13743 := by decide +kernel

private theorem ok_root_1_10_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.l T4_10.r.r T5_1.l.r suffix13743 = some suffix13744 := by decide +kernel

private theorem ok_root_1_10_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.l suffix13744 = some suffix13745 := by decide +kernel

private theorem ok_root_1_10_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.r.l T5_1.l.r suffix13745 = some suffix13746 := by decide +kernel

private theorem ok_root_1_10_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.l suffix13746 = some suffix13747 := by decide +kernel

private theorem ok_root_1_10_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.l.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.l T3_1.r.r T4_10.r.r T5_1.l.r suffix13747 = some suffix13748 := by decide +kernel

private theorem ok_root_1_10_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.l suffix13748 = some suffix13769 := by decide +kernel

private theorem ok_root_1_10_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.r.l T5_1.l.r suffix13769 = some suffix13800 := by decide +kernel

private theorem ok_root_1_10_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.l suffix13800 = some suffix13801 := by decide +kernel

private theorem ok_root_1_10_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.l.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.l T4_10.r.r T5_1.l.r suffix13801 = some suffix13802 := by decide +kernel

private theorem ok_root_1_10_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.l suffix13802 = some suffix13831 := by decide +kernel

private theorem ok_root_1_10_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.l.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.r.l T5_1.l.r suffix13831 = some suffix13864 := by decide +kernel

private theorem ok_root_1_10_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.l.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.l suffix13864 = some suffix13865 := by decide +kernel

private theorem ok_root_1_10_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_8.r.r.v).add T3_1.r.r.v).add T4_10.r.r.v).add T5_1.l.r.v) T1_7.r.r T2_8.r.r T3_1.r.r T4_10.r.r T5_1.l.r suffix13865 = some suffix13866 := by decide +kernel

private theorem ok_root_1_10_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.l.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_1.l suffix13280 = some suffix13866 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_8.r T3_1.r T4_10.r T5_1.l suffix13281 = some suffix13866
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13457)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13314)
            · exact ok_root_1_10_1_b30_b0
            · exact ok_root_1_10_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13362)
            · exact ok_root_1_10_1_b30_b2
            · exact ok_root_1_10_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13406)
            · exact ok_root_1_10_1_b30_b4
            · exact ok_root_1_10_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13456)
            · exact ok_root_1_10_1_b30_b6
            · exact ok_root_1_10_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13490)
            · exact ok_root_1_10_1_b30_b8
            · exact ok_root_1_10_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13549)
            · exact ok_root_1_10_1_b30_b10
            · exact ok_root_1_10_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13612)
            · exact ok_root_1_10_1_b30_b12
            · exact ok_root_1_10_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13674)
            · exact ok_root_1_10_1_b30_b14
            · exact ok_root_1_10_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13726)
            · exact ok_root_1_10_1_b30_b16
            · exact ok_root_1_10_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13743)
            · exact ok_root_1_10_1_b30_b18
            · exact ok_root_1_10_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13745)
            · exact ok_root_1_10_1_b30_b20
            · exact ok_root_1_10_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13747)
            · exact ok_root_1_10_1_b30_b22
            · exact ok_root_1_10_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13800)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13769)
            · exact ok_root_1_10_1_b30_b24
            · exact ok_root_1_10_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13801)
            · exact ok_root_1_10_1_b30_b26
            · exact ok_root_1_10_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13831)
            · exact ok_root_1_10_1_b30_b28
            · exact ok_root_1_10_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13865)
            · exact ok_root_1_10_1_b30_b30
            · exact ok_root_1_10_1_b30_b31

private theorem ok_root_1_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_1.r suffix13866 = some suffix13967 := by decide +kernel

private theorem ok_root_1_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_1.v) T1_7 T2_8 T3_1 T4_10 T5_1 suffix7830 = some suffix13967 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_10 T5_1 suffix7831 = some suffix13967
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7988)
            · exact ok_root_1_10_1_b0
            · exact ok_root_1_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
            · exact ok_root_1_10_1_b2
            · exact ok_root_1_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
            · exact ok_root_1_10_1_b4
            · exact ok_root_1_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8499)
            · exact ok_root_1_10_1_b6
            · exact ok_root_1_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9015)
            · exact ok_root_1_10_1_b8
            · exact ok_root_1_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9453)
            · exact ok_root_1_10_1_b10
            · exact ok_root_1_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_1_10_1_b12
            · exact ok_root_1_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11398)
            · exact ok_root_1_10_1_b14
            · exact ok_root_1_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11572)
            · exact ok_root_1_10_1_b16
            · exact ok_root_1_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
            · exact ok_root_1_10_1_b18
            · exact ok_root_1_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11749)
            · exact ok_root_1_10_1_b20
            · exact ok_root_1_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11784)
            · exact ok_root_1_10_1_b22
            · exact ok_root_1_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12086)
            · exact ok_root_1_10_1_b24
            · exact ok_root_1_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_1_10_1_b26
            · exact ok_root_1_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13136)
            · exact ok_root_1_10_1_b28
            · exact ok_root_1_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13866)
            · exact ok_root_1_10_1_b30
            · exact ok_root_1_10_1_b31

private theorem ok_root_1_10_2 : run_root_1_10 T5_2 suffix13967 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_3 : run_root_1_10 T5_3 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_4 : run_root_1_10 T5_4 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_5 : run_root_1_10 T5_5 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_6 : run_root_1_10 T5_6 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_7 : run_root_1_10 T5_7 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_8 : run_root_1_10 T5_8 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_9 : run_root_1_10 T5_9 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_10 : run_root_1_10 T5_10 suffix13969 = some suffix13969 := by decide +kernel

private theorem ok_root_1_10_11 : run_root_1_10 T5_11 suffix13969 = some suffix13972 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix3137 = some suffix13972 := by
  have h12 : allH [] run_root_1_10 suffix13972 = some suffix13972 := rfl
  have h11 := prepend (f := run_root_1_10) ok_root_1_10_11 h12
  have h10 := prepend (f := run_root_1_10) ok_root_1_10_10 h11
  have h9 := prepend (f := run_root_1_10) ok_root_1_10_9 h10
  have h8 := prepend (f := run_root_1_10) ok_root_1_10_8 h9
  have h7 := prepend (f := run_root_1_10) ok_root_1_10_7 h8
  have h6 := prepend (f := run_root_1_10) ok_root_1_10_6 h7
  have h5 := prepend (f := run_root_1_10) ok_root_1_10_5 h6
  have h4 := prepend (f := run_root_1_10) ok_root_1_10_4 h5
  have h3 := prepend (f := run_root_1_10) ok_root_1_10_3 h4
  have h2 := prepend (f := run_root_1_10) ok_root_1_10_2 h3
  have h1 := prepend (f := run_root_1_10) ok_root_1_10_1 h2
  have h0 := prepend (f := run_root_1_10) ok_root_1_10_0 h1
  exact h0

private theorem ok_root_1_11 : run_root_1 T4_11 suffix13972 = some suffix14035 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix14035 := by
  have h12 : allH [] run_root_1 suffix14035 = some suffix14035 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_2.v).add v.v) T1_7 T2_8 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix14035 = some suffix14036 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix14036 = some suffix14036 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix14036 = some suffix14037 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix14037 = some suffix14039 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix14039 = some suffix14041 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix14041 = some suffix14043 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix14043 = some suffix14045 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix14045 = some suffix14045 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix14045 = some suffix14046 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix14046 = some suffix14083 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix14083 = some suffix14316 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix14316 = some suffix14326 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix14035 = some suffix14326 := by
  have h12 : allH [] run_root_2 suffix14326 = some suffix14326 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix14326 = some suffix14372 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_4.v).add v.v) T1_7 T2_8 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix14372 = some suffix14372 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix14372 = some suffix14372 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix14372 = some suffix14372 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix14372 = some suffix14373 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix14373 = some suffix14375 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix14375 = some suffix14379 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix14379 = some suffix14387 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix14387 = some suffix14390 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix14390 = some suffix14393 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix14393 = some suffix14569 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix14569 = some suffix14699 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14699 = some suffix14701 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix14372 = some suffix14701 := by
  have h12 : allH [] run_root_4 suffix14701 = some suffix14701 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14701 = some suffix14744 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14744 = some suffix14753 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14753 = some suffix14760 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14760 = some suffix14779 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14779 = some suffix14810 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14810 = some suffix14823 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14823 = some suffix14833 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_8.v) T1_7 T2_8 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_8 L3 L4 L5 hs_7_8 = true := by
  rw [Replay07_08.original]
  exact Replay07_08.checked
#print axioms sub2_7_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
