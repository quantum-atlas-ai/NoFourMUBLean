import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell03_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_0.v).add v.v) T1_3 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add v.v) T1_3 T2_0 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix49 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix49 = some suffix49 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix49 = some suffix49 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix49 = some suffix49 := by decide +kernel

private theorem ok_root_1_4 : run_root_1 T4_4 suffix49 = some suffix51 := by decide +kernel

private noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add v.v) T1_3 T2_0 T3_1 T4_5 v

private theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix51 = some suffix51 := by decide +kernel

private theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix51 = some suffix54 := by decide +kernel

private theorem ok_root_1_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.l suffix55 = some suffix59 := by decide +kernel

private theorem ok_root_1_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.r suffix59 = some suffix60 := by decide +kernel

private theorem ok_root_1_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.l suffix60 = some suffix193 := by decide +kernel

private theorem ok_root_1_5_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l suffix194 = some suffix195 := by decide +kernel

private theorem ok_root_1_5_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r suffix195 = some suffix196 := by decide +kernel

private theorem ok_root_1_5_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l suffix196 = some suffix197 := by decide +kernel

private theorem ok_root_1_5_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r suffix197 = some suffix198 := by decide +kernel

private theorem ok_root_1_5_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l suffix198 = some suffix199 := by decide +kernel

private theorem ok_root_1_5_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r suffix199 = some suffix200 := by decide +kernel

private theorem ok_root_1_5_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l suffix200 = some suffix233 := by decide +kernel

private theorem ok_root_1_5_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r suffix233 = some suffix266 := by decide +kernel

private theorem ok_root_1_5_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l suffix266 = some suffix267 := by decide +kernel

private theorem ok_root_1_5_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r suffix267 = some suffix268 := by decide +kernel

private theorem ok_root_1_5_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l suffix268 = some suffix269 := by decide +kernel

private theorem ok_root_1_5_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r suffix269 = some suffix270 := by decide +kernel

private theorem ok_root_1_5_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l suffix270 = some suffix297 := by decide +kernel

private theorem ok_root_1_5_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r suffix297 = some suffix298 := by decide +kernel

private theorem ok_root_1_5_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l suffix298 = some suffix331 := by decide +kernel

private theorem ok_root_1_5_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r suffix331 = some suffix364 := by decide +kernel

private theorem ok_root_1_5_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l suffix364 = some suffix365 := by decide +kernel

private theorem ok_root_1_5_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r suffix365 = some suffix366 := by decide +kernel

private theorem ok_root_1_5_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l suffix366 = some suffix367 := by decide +kernel

private theorem ok_root_1_5_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r suffix367 = some suffix368 := by decide +kernel

private theorem ok_root_1_5_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l suffix368 = some suffix397 := by decide +kernel

private theorem ok_root_1_5_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r suffix397 = some suffix420 := by decide +kernel

private theorem ok_root_1_5_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l suffix420 = some suffix453 := by decide +kernel

private theorem ok_root_1_5_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r suffix453 = some suffix485 := by decide +kernel

private theorem ok_root_1_5_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l suffix485 = some suffix486 := by decide +kernel

private theorem ok_root_1_5_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r suffix486 = some suffix487 := by decide +kernel

private theorem ok_root_1_5_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l suffix487 = some suffix488 := by decide +kernel

private theorem ok_root_1_5_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r suffix488 = some suffix489 := by decide +kernel

private theorem ok_root_1_5_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l suffix489 = some suffix511 := by decide +kernel

private theorem ok_root_1_5_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r suffix511 = some suffix544 := by decide +kernel

private theorem ok_root_1_5_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l suffix544 = some suffix577 := by decide +kernel

private theorem ok_root_1_5_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r suffix577 = some suffix610 := by decide +kernel

private theorem ok_root_1_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.r suffix193 = some suffix610 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.r suffix194 = some suffix610
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix195)
            · exact ok_root_1_5_4_b3_b0
            · exact ok_root_1_5_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix197)
            · exact ok_root_1_5_4_b3_b2
            · exact ok_root_1_5_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix199)
            · exact ok_root_1_5_4_b3_b4
            · exact ok_root_1_5_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix233)
            · exact ok_root_1_5_4_b3_b6
            · exact ok_root_1_5_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_1_5_4_b3_b8
            · exact ok_root_1_5_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
            · exact ok_root_1_5_4_b3_b10
            · exact ok_root_1_5_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
            · exact ok_root_1_5_4_b3_b12
            · exact ok_root_1_5_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_5_4_b3_b14
            · exact ok_root_1_5_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_1_5_4_b3_b16
            · exact ok_root_1_5_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
            · exact ok_root_1_5_4_b3_b18
            · exact ok_root_1_5_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
            · exact ok_root_1_5_4_b3_b20
            · exact ok_root_1_5_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
            · exact ok_root_1_5_4_b3_b22
            · exact ok_root_1_5_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_1_5_4_b3_b24
            · exact ok_root_1_5_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix488)
            · exact ok_root_1_5_4_b3_b26
            · exact ok_root_1_5_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_1_5_4_b3_b28
            · exact ok_root_1_5_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_1_5_4_b3_b30
            · exact ok_root_1_5_4_b3_b31

private theorem ok_root_1_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.l suffix610 = some suffix611 := by decide +kernel

private theorem ok_root_1_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.r suffix611 = some suffix612 := by decide +kernel

private theorem ok_root_1_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.l suffix612 = some suffix717 := by decide +kernel

private theorem ok_root_1_5_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l suffix718 = some suffix719 := by decide +kernel

private theorem ok_root_1_5_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r suffix719 = some suffix720 := by decide +kernel

private theorem ok_root_1_5_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l suffix720 = some suffix753 := by decide +kernel

private theorem ok_root_1_5_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r suffix753 = some suffix784 := by decide +kernel

private theorem ok_root_1_5_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l suffix784 = some suffix785 := by decide +kernel

private theorem ok_root_1_5_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r suffix785 = some suffix786 := by decide +kernel

private theorem ok_root_1_5_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l suffix786 = some suffix807 := by decide +kernel

private theorem ok_root_1_5_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r suffix807 = some suffix808 := by decide +kernel

private theorem ok_root_1_5_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l suffix808 = some suffix823 := by decide +kernel

private theorem ok_root_1_5_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r suffix823 = some suffix824 := by decide +kernel

private theorem ok_root_1_5_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l suffix824 = some suffix857 := by decide +kernel

private theorem ok_root_1_5_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r suffix857 = some suffix890 := by decide +kernel

private theorem ok_root_1_5_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l suffix890 = some suffix891 := by decide +kernel

private theorem ok_root_1_5_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r suffix891 = some suffix892 := by decide +kernel

private theorem ok_root_1_5_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l suffix892 = some suffix916 := by decide +kernel

private theorem ok_root_1_5_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r suffix916 = some suffix942 := by decide +kernel

private theorem ok_root_1_5_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l suffix942 = some suffix943 := by decide +kernel

private theorem ok_root_1_5_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r suffix943 = some suffix944 := by decide +kernel

private theorem ok_root_1_5_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l suffix944 = some suffix977 := by decide +kernel

private theorem ok_root_1_5_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r suffix977 = some suffix1010 := by decide +kernel

private theorem ok_root_1_5_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l suffix1010 = some suffix1011 := by decide +kernel

private theorem ok_root_1_5_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r suffix1011 = some suffix1012 := by decide +kernel

private theorem ok_root_1_5_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l suffix1012 = some suffix1033 := by decide +kernel

private theorem ok_root_1_5_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r suffix1033 = some suffix1034 := by decide +kernel

private theorem ok_root_1_5_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l suffix1034 = some suffix1050 := by decide +kernel

private theorem ok_root_1_5_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r suffix1050 = some suffix1051 := by decide +kernel

private theorem ok_root_1_5_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l suffix1051 = some suffix1084 := by decide +kernel

private theorem ok_root_1_5_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r suffix1084 = some suffix1117 := by decide +kernel

private theorem ok_root_1_5_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l suffix1117 = some suffix1118 := by decide +kernel

private theorem ok_root_1_5_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r suffix1118 = some suffix1119 := by decide +kernel

private theorem ok_root_1_5_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l suffix1119 = some suffix1145 := by decide +kernel

private theorem ok_root_1_5_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r suffix1145 = some suffix1178 := by decide +kernel

private theorem ok_root_1_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.r suffix717 = some suffix1178 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.r suffix718 = some suffix1178
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix784)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
            · exact ok_root_1_5_4_b7_b0
            · exact ok_root_1_5_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_1_5_4_b7_b2
            · exact ok_root_1_5_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
            · exact ok_root_1_5_4_b7_b4
            · exact ok_root_1_5_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_1_5_4_b7_b6
            · exact ok_root_1_5_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_1_5_4_b7_b8
            · exact ok_root_1_5_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_1_5_4_b7_b10
            · exact ok_root_1_5_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_1_5_4_b7_b12
            · exact ok_root_1_5_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_1_5_4_b7_b14
            · exact ok_root_1_5_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_1_5_4_b7_b16
            · exact ok_root_1_5_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
            · exact ok_root_1_5_4_b7_b18
            · exact ok_root_1_5_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_1_5_4_b7_b20
            · exact ok_root_1_5_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_1_5_4_b7_b22
            · exact ok_root_1_5_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_1_5_4_b7_b24
            · exact ok_root_1_5_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
            · exact ok_root_1_5_4_b7_b26
            · exact ok_root_1_5_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1118)
            · exact ok_root_1_5_4_b7_b28
            · exact ok_root_1_5_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_1_5_4_b7_b30
            · exact ok_root_1_5_4_b7_b31

private theorem ok_root_1_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.l suffix1178 = some suffix1178 := by decide +kernel

private theorem ok_root_1_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_4.r suffix1178 = some suffix1179 := by decide +kernel

private theorem ok_root_1_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.l suffix1179 = some suffix1183 := by decide +kernel

private theorem ok_root_1_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_4.r suffix1183 = some suffix1334 := by decide +kernel

private theorem ok_root_1_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.l suffix1334 = some suffix1334 := by decide +kernel

private theorem ok_root_1_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_4.r suffix1334 = some suffix1335 := by decide +kernel

private theorem ok_root_1_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.l suffix1335 = some suffix1338 := by decide +kernel

private theorem ok_root_1_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_4.r suffix1338 = some suffix1535 := by decide +kernel

private theorem ok_root_1_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.l suffix1535 = some suffix1536 := by decide +kernel

private theorem ok_root_1_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_4.r suffix1536 = some suffix1537 := by decide +kernel

private theorem ok_root_1_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.l suffix1537 = some suffix1541 := by decide +kernel

private theorem ok_root_1_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_4.r suffix1541 = some suffix1653 := by decide +kernel

private theorem ok_root_1_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.l suffix1653 = some suffix1654 := by decide +kernel

private theorem ok_root_1_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_4.r suffix1654 = some suffix1655 := by decide +kernel

private theorem ok_root_1_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.l suffix1655 = some suffix1661 := by decide +kernel

private theorem ok_root_1_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_4.r suffix1661 = some suffix1806 := by decide +kernel

private theorem ok_root_1_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.l suffix1806 = some suffix1806 := by decide +kernel

private theorem ok_root_1_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_4.r suffix1806 = some suffix1807 := by decide +kernel

private theorem ok_root_1_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.l suffix1807 = some suffix1807 := by decide +kernel

private theorem ok_root_1_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_4.r suffix1807 = some suffix1847 := by decide +kernel

private theorem ok_root_1_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.l suffix1847 = some suffix1847 := by decide +kernel

private theorem ok_root_1_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_4.r suffix1847 = some suffix1848 := by decide +kernel

private theorem ok_root_1_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.l suffix1848 = some suffix1849 := by decide +kernel

private theorem ok_root_1_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_4.r suffix1849 = some suffix1912 := by decide +kernel

private theorem ok_root_1_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_4.v) T1_3 T2_0 T3_1 T4_5 T5_4 suffix54 = some suffix1912 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_5 T5_4 suffix55 = some suffix1912
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1535)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_1_5_4_b0
            · exact ok_root_1_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix193)
            · exact ok_root_1_5_4_b2
            · exact ok_root_1_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_1_5_4_b4
            · exact ok_root_1_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix717)
            · exact ok_root_1_5_4_b6
            · exact ok_root_1_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_1_5_4_b8
            · exact ok_root_1_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_1_5_4_b10
            · exact ok_root_1_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_1_5_4_b12
            · exact ok_root_1_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1338)
            · exact ok_root_1_5_4_b14
            · exact ok_root_1_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_1_5_4_b16
            · exact ok_root_1_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1541)
            · exact ok_root_1_5_4_b18
            · exact ok_root_1_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_1_5_4_b20
            · exact ok_root_1_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_1_5_4_b22
            · exact ok_root_1_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
            · exact ok_root_1_5_4_b24
            · exact ok_root_1_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_1_5_4_b26
            · exact ok_root_1_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
            · exact ok_root_1_5_4_b28
            · exact ok_root_1_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1849)
            · exact ok_root_1_5_4_b30
            · exact ok_root_1_5_4_b31

private theorem ok_root_1_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.l suffix1913 = some suffix1914 := by decide +kernel

private theorem ok_root_1_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_5.r suffix1914 = some suffix1914 := by decide +kernel

private theorem ok_root_1_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.l suffix1914 = some suffix1999 := by decide +kernel

private theorem ok_root_1_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_5.r suffix1999 = some suffix2000 := by decide +kernel

private theorem ok_root_1_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.l suffix2000 = some suffix2001 := by decide +kernel

private theorem ok_root_1_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_5.r suffix2001 = some suffix2001 := by decide +kernel

private theorem ok_root_1_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.l suffix2001 = some suffix2080 := by decide +kernel

private theorem ok_root_1_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_5.r suffix2080 = some suffix2080 := by decide +kernel

private theorem ok_root_1_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.l suffix2080 = some suffix2081 := by decide +kernel

private theorem ok_root_1_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.l T5_5.r suffix2081 = some suffix2081 := by decide +kernel

private theorem ok_root_1_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.l suffix2081 = some suffix2215 := by decide +kernel

private theorem ok_root_1_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_5.r T5_5.r suffix2215 = some suffix2216 := by decide +kernel

private theorem ok_root_1_5_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.l suffix2216 = some suffix2217 := by decide +kernel

private theorem ok_root_1_5_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.l T5_5.r suffix2217 = some suffix2217 := by decide +kernel

private theorem ok_root_1_5_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.l suffix2217 = some suffix2382 := by decide +kernel

private theorem ok_root_1_5_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_5.r T5_5.r suffix2382 = some suffix2383 := by decide +kernel

private theorem ok_root_1_5_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.l suffix2383 = some suffix2384 := by decide +kernel

private theorem ok_root_1_5_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.l T5_5.r suffix2384 = some suffix2384 := by decide +kernel

private theorem ok_root_1_5_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.l suffix2384 = some suffix2430 := by decide +kernel

private theorem ok_root_1_5_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_5.r T5_5.r suffix2430 = some suffix2431 := by decide +kernel

private theorem ok_root_1_5_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.l suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_1_5_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.l T5_5.r suffix2432 = some suffix2432 := by decide +kernel

private theorem ok_root_1_5_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.l suffix2432 = some suffix2487 := by decide +kernel

private theorem ok_root_1_5_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_5.r T5_5.r suffix2487 = some suffix2488 := by decide +kernel

private theorem ok_root_1_5_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.l suffix2488 = some suffix2489 := by decide +kernel

private theorem ok_root_1_5_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.l T5_5.r suffix2489 = some suffix2489 := by decide +kernel

private theorem ok_root_1_5_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.l suffix2489 = some suffix2576 := by decide +kernel

private theorem ok_root_1_5_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_5.r T5_5.r suffix2576 = some suffix2580 := by decide +kernel

private theorem ok_root_1_5_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.l suffix2580 = some suffix2581 := by decide +kernel

private theorem ok_root_1_5_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.l T5_5.r suffix2581 = some suffix2581 := by decide +kernel

private theorem ok_root_1_5_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.l suffix2581 = some suffix2742 := by decide +kernel

private theorem ok_root_1_5_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_5.r T5_5.r suffix2742 = some suffix2749 := by decide +kernel

private theorem ok_root_1_5_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_5.v) T1_3 T2_0 T3_1 T4_5 T5_5 suffix1912 = some suffix2749 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_5 T5_5 suffix1913 = some suffix2749
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1914)
            · exact ok_root_1_5_5_b0
            · exact ok_root_1_5_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1999)
            · exact ok_root_1_5_5_b2
            · exact ok_root_1_5_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2001)
            · exact ok_root_1_5_5_b4
            · exact ok_root_1_5_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
            · exact ok_root_1_5_5_b6
            · exact ok_root_1_5_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
            · exact ok_root_1_5_5_b8
            · exact ok_root_1_5_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_1_5_5_b10
            · exact ok_root_1_5_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_1_5_5_b12
            · exact ok_root_1_5_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2382)
            · exact ok_root_1_5_5_b14
            · exact ok_root_1_5_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2488)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
            · exact ok_root_1_5_5_b16
            · exact ok_root_1_5_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
            · exact ok_root_1_5_5_b18
            · exact ok_root_1_5_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
            · exact ok_root_1_5_5_b20
            · exact ok_root_1_5_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2487)
            · exact ok_root_1_5_5_b22
            · exact ok_root_1_5_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2489)
            · exact ok_root_1_5_5_b24
            · exact ok_root_1_5_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_1_5_5_b26
            · exact ok_root_1_5_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_1_5_5_b28
            · exact ok_root_1_5_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_1_5_5_b30
            · exact ok_root_1_5_5_b31

private theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix2749 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5_11 : run_root_1_5 T5_11 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_5 : run_root_1 T4_5 suffix51 = some suffix2750 := by
  have h12 : allH [] run_root_1_5 suffix2750 = some suffix2750 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

private noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_6.v).add v.v) T1_3 T2_0 T3_1 T4_6 v

private theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix2750 = some suffix2750 := by decide +kernel

private theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix2750 = some suffix2753 := by decide +kernel

private theorem ok_root_1_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.l suffix2754 = some suffix2886 := by decide +kernel

private theorem ok_root_1_6_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix2887 = some suffix2888 := by decide +kernel

private theorem ok_root_1_6_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix2888 = some suffix2889 := by decide +kernel

private theorem ok_root_1_6_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix2889 = some suffix2890 := by decide +kernel

private theorem ok_root_1_6_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_1_6_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix2891 = some suffix2924 := by decide +kernel

private theorem ok_root_1_6_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix2924 = some suffix2957 := by decide +kernel

private theorem ok_root_1_6_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix2957 = some suffix2989 := by decide +kernel

private theorem ok_root_1_6_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix2989 = some suffix3022 := by decide +kernel

private theorem ok_root_1_6_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix3022 = some suffix3023 := by decide +kernel

private theorem ok_root_1_6_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix3023 = some suffix3024 := by decide +kernel

private theorem ok_root_1_6_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix3024 = some suffix3025 := by decide +kernel

private theorem ok_root_1_6_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_1_6_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix3026 = some suffix3059 := by decide +kernel

private theorem ok_root_1_6_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix3059 = some suffix3092 := by decide +kernel

private theorem ok_root_1_6_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix3092 = some suffix3125 := by decide +kernel

private theorem ok_root_1_6_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix3125 = some suffix3158 := by decide +kernel

private theorem ok_root_1_6_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix3158 = some suffix3159 := by decide +kernel

private theorem ok_root_1_6_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix3159 = some suffix3160 := by decide +kernel

private theorem ok_root_1_6_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix3160 = some suffix3161 := by decide +kernel

private theorem ok_root_1_6_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix3161 = some suffix3162 := by decide +kernel

private theorem ok_root_1_6_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix3162 = some suffix3192 := by decide +kernel

private theorem ok_root_1_6_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix3192 = some suffix3225 := by decide +kernel

private theorem ok_root_1_6_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix3225 = some suffix3242 := by decide +kernel

private theorem ok_root_1_6_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix3242 = some suffix3268 := by decide +kernel

private theorem ok_root_1_6_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix3268 = some suffix3269 := by decide +kernel

private theorem ok_root_1_6_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix3269 = some suffix3270 := by decide +kernel

private theorem ok_root_1_6_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix3270 = some suffix3271 := by decide +kernel

private theorem ok_root_1_6_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix3271 = some suffix3272 := by decide +kernel

private theorem ok_root_1_6_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.l suffix3272 = some suffix3305 := by decide +kernel

private theorem ok_root_1_6_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.l T5_4.r.r suffix3305 = some suffix3338 := by decide +kernel

private theorem ok_root_1_6_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.l suffix3338 = some suffix3368 := by decide +kernel

private theorem ok_root_1_6_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_6.l.r T5_4.r.r suffix3368 = some suffix3401 := by decide +kernel

private theorem ok_root_1_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.r suffix2886 = some suffix3401 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.l T4_6.l T5_4.r suffix2887 = some suffix3401
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2888)
            · exact ok_root_1_6_4_b1_b0
            · exact ok_root_1_6_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_1_6_4_b1_b2
            · exact ok_root_1_6_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2924)
            · exact ok_root_1_6_4_b1_b4
            · exact ok_root_1_6_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
            · exact ok_root_1_6_4_b1_b6
            · exact ok_root_1_6_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_1_6_4_b1_b8
            · exact ok_root_1_6_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_1_6_4_b1_b10
            · exact ok_root_1_6_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3059)
            · exact ok_root_1_6_4_b1_b12
            · exact ok_root_1_6_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
            · exact ok_root_1_6_4_b1_b14
            · exact ok_root_1_6_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_1_6_4_b1_b16
            · exact ok_root_1_6_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_1_6_4_b1_b18
            · exact ok_root_1_6_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
            · exact ok_root_1_6_4_b1_b20
            · exact ok_root_1_6_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
            · exact ok_root_1_6_4_b1_b22
            · exact ok_root_1_6_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3269)
            · exact ok_root_1_6_4_b1_b24
            · exact ok_root_1_6_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_1_6_4_b1_b26
            · exact ok_root_1_6_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
            · exact ok_root_1_6_4_b1_b28
            · exact ok_root_1_6_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3368)
            · exact ok_root_1_6_4_b1_b30
            · exact ok_root_1_6_4_b1_b31

private theorem ok_root_1_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.l suffix3401 = some suffix3404 := by decide +kernel

private theorem ok_root_1_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_4.r suffix3404 = some suffix3523 := by decide +kernel

private theorem ok_root_1_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_4.l suffix3523 = some suffix3756 := by decide +kernel

private theorem ok_root_1_6_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix3757 = some suffix3790 := by decide +kernel

private theorem ok_root_1_6_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix3790 = some suffix3823 := by decide +kernel

private theorem ok_root_1_6_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix3823 = some suffix3856 := by decide +kernel

private theorem ok_root_1_6_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix3856 = some suffix3889 := by decide +kernel

private theorem ok_root_1_6_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix3889 = some suffix3917 := by decide +kernel

private theorem ok_root_1_6_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix3917 = some suffix3918 := by decide +kernel

private theorem ok_root_1_6_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix3918 = some suffix3937 := by decide +kernel

private theorem ok_root_1_6_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix3937 = some suffix3958 := by decide +kernel

private theorem ok_root_1_6_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix3958 = some suffix3991 := by decide +kernel

private theorem ok_root_1_6_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix3991 = some suffix4024 := by decide +kernel

private theorem ok_root_1_6_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix4024 = some suffix4057 := by decide +kernel

private theorem ok_root_1_6_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix4057 = some suffix4090 := by decide +kernel

private theorem ok_root_1_6_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix4090 = some suffix4123 := by decide +kernel

private theorem ok_root_1_6_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix4123 = some suffix4156 := by decide +kernel

private theorem ok_root_1_6_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix4156 = some suffix4189 := by decide +kernel

private theorem ok_root_1_6_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix4189 = some suffix4222 := by decide +kernel

private theorem ok_root_1_6_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix4222 = some suffix4255 := by decide +kernel

private theorem ok_root_1_6_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix4255 = some suffix4288 := by decide +kernel

private theorem ok_root_1_6_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix4288 = some suffix4314 := by decide +kernel

private theorem ok_root_1_6_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix4314 = some suffix4343 := by decide +kernel

private theorem ok_root_1_6_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix4343 = some suffix4370 := by decide +kernel

private theorem ok_root_1_6_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix4370 = some suffix4396 := by decide +kernel

private theorem ok_root_1_6_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix4396 = some suffix4404 := by decide +kernel

private theorem ok_root_1_6_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix4404 = some suffix4421 := by decide +kernel

private theorem ok_root_1_6_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix4421 = some suffix4454 := by decide +kernel

private theorem ok_root_1_6_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix4454 = some suffix4487 := by decide +kernel

private theorem ok_root_1_6_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix4487 = some suffix4520 := by decide +kernel

private theorem ok_root_1_6_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix4520 = some suffix4553 := by decide +kernel

private theorem ok_root_1_6_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix4553 = some suffix4586 := by decide +kernel

private theorem ok_root_1_6_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix4586 = some suffix4619 := by decide +kernel

private theorem ok_root_1_6_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix4619 = some suffix4649 := by decide +kernel

private theorem ok_root_1_6_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix4649 = some suffix4682 := by decide +kernel

private theorem ok_root_1_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_4.r suffix3756 = some suffix4682 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.r T4_6.l T5_4.r suffix3757 = some suffix4682
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4222)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3958)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3790)
            · exact ok_root_1_6_4_b5_b0
            · exact ok_root_1_6_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3856)
            · exact ok_root_1_6_4_b5_b2
            · exact ok_root_1_6_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3917)
            · exact ok_root_1_6_4_b5_b4
            · exact ok_root_1_6_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3937)
            · exact ok_root_1_6_4_b5_b6
            · exact ok_root_1_6_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4090)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3991)
            · exact ok_root_1_6_4_b5_b8
            · exact ok_root_1_6_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
            · exact ok_root_1_6_4_b5_b10
            · exact ok_root_1_6_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_1_6_4_b5_b12
            · exact ok_root_1_6_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4189)
            · exact ok_root_1_6_4_b5_b14
            · exact ok_root_1_6_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_1_6_4_b5_b16
            · exact ok_root_1_6_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
            · exact ok_root_1_6_4_b5_b18
            · exact ok_root_1_6_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
            · exact ok_root_1_6_4_b5_b20
            · exact ok_root_1_6_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
            · exact ok_root_1_6_4_b5_b22
            · exact ok_root_1_6_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4454)
            · exact ok_root_1_6_4_b5_b24
            · exact ok_root_1_6_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4520)
            · exact ok_root_1_6_4_b5_b26
            · exact ok_root_1_6_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_1_6_4_b5_b28
            · exact ok_root_1_6_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4649)
            · exact ok_root_1_6_4_b5_b30
            · exact ok_root_1_6_4_b5_b31

private theorem ok_root_1_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_4.l suffix4682 = some suffix4688 := by decide +kernel

private theorem ok_root_1_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_4.r suffix4688 = some suffix4925 := by decide +kernel

private theorem ok_root_1_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_4.l suffix4925 = some suffix4932 := by decide +kernel

private theorem ok_root_1_6_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_4.r.l suffix4933 = some suffix4934 := by decide +kernel

private theorem ok_root_1_6_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_4.r.r suffix4934 = some suffix4935 := by decide +kernel

private theorem ok_root_1_6_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_4.r.l suffix4935 = some suffix4936 := by decide +kernel

private theorem ok_root_1_6_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_4.r.r suffix4936 = some suffix4937 := by decide +kernel

private theorem ok_root_1_6_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_4.r.l suffix4937 = some suffix4970 := by decide +kernel

private theorem ok_root_1_6_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_4.r.r suffix4970 = some suffix5003 := by decide +kernel

private theorem ok_root_1_6_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_4.r.l suffix5003 = some suffix5036 := by decide +kernel

private theorem ok_root_1_6_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_4.r.r suffix5036 = some suffix5069 := by decide +kernel

private theorem ok_root_1_6_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_4.r.l suffix5069 = some suffix5070 := by decide +kernel

private theorem ok_root_1_6_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_4.r.r suffix5070 = some suffix5071 := by decide +kernel

private theorem ok_root_1_6_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_4.r.l suffix5071 = some suffix5072 := by decide +kernel

private theorem ok_root_1_6_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_4.r.r suffix5072 = some suffix5073 := by decide +kernel

private theorem ok_root_1_6_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_4.r.l suffix5073 = some suffix5074 := by decide +kernel

private theorem ok_root_1_6_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_4.r.r suffix5074 = some suffix5105 := by decide +kernel

private theorem ok_root_1_6_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_4.r.l suffix5105 = some suffix5106 := by decide +kernel

private theorem ok_root_1_6_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_4.r.r suffix5106 = some suffix5139 := by decide +kernel

private theorem ok_root_1_6_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_4.r.l suffix5139 = some suffix5140 := by decide +kernel

private theorem ok_root_1_6_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_4.r.r suffix5140 = some suffix5141 := by decide +kernel

private theorem ok_root_1_6_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_4.r.l suffix5141 = some suffix5142 := by decide +kernel

private theorem ok_root_1_6_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_4.r.r suffix5142 = some suffix5143 := by decide +kernel

private theorem ok_root_1_6_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_4.r.l suffix5143 = some suffix5174 := by decide +kernel

private theorem ok_root_1_6_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_4.r.r suffix5174 = some suffix5207 := by decide +kernel

private theorem ok_root_1_6_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_4.r.l suffix5207 = some suffix5235 := by decide +kernel

private theorem ok_root_1_6_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_4.r.r suffix5235 = some suffix5268 := by decide +kernel

private theorem ok_root_1_6_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_4.r.l suffix5268 = some suffix5268 := by decide +kernel

private theorem ok_root_1_6_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_4.r.r suffix5268 = some suffix5269 := by decide +kernel

private theorem ok_root_1_6_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_4.r.l suffix5269 = some suffix5269 := by decide +kernel

private theorem ok_root_1_6_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_4.r.r suffix5269 = some suffix5270 := by decide +kernel

private theorem ok_root_1_6_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_4.r.l suffix5270 = some suffix5271 := by decide +kernel

private theorem ok_root_1_6_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_4.r.r suffix5271 = some suffix5301 := by decide +kernel

private theorem ok_root_1_6_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_4.r.l suffix5301 = some suffix5302 := by decide +kernel

private theorem ok_root_1_6_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_4.r.r suffix5302 = some suffix5333 := by decide +kernel

private theorem ok_root_1_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_4.r suffix4932 = some suffix5333 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.l T4_6.l T5_4.r suffix4933 = some suffix5333
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5139)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_1_6_4_b9_b0
            · exact ok_root_1_6_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
            · exact ok_root_1_6_4_b9_b2
            · exact ok_root_1_6_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
            · exact ok_root_1_6_4_b9_b4
            · exact ok_root_1_6_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5036)
            · exact ok_root_1_6_4_b9_b6
            · exact ok_root_1_6_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_1_6_4_b9_b8
            · exact ok_root_1_6_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5072)
            · exact ok_root_1_6_4_b9_b10
            · exact ok_root_1_6_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
            · exact ok_root_1_6_4_b9_b12
            · exact ok_root_1_6_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
            · exact ok_root_1_6_4_b9_b14
            · exact ok_root_1_6_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
            · exact ok_root_1_6_4_b9_b16
            · exact ok_root_1_6_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_1_6_4_b9_b18
            · exact ok_root_1_6_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_1_6_4_b9_b20
            · exact ok_root_1_6_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5235)
            · exact ok_root_1_6_4_b9_b22
            · exact ok_root_1_6_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
            · exact ok_root_1_6_4_b9_b24
            · exact ok_root_1_6_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5269)
            · exact ok_root_1_6_4_b9_b26
            · exact ok_root_1_6_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5271)
            · exact ok_root_1_6_4_b9_b28
            · exact ok_root_1_6_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5302)
            · exact ok_root_1_6_4_b9_b30
            · exact ok_root_1_6_4_b9_b31

private theorem ok_root_1_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_4.l suffix5333 = some suffix5334 := by decide +kernel

private theorem ok_root_1_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_4.r suffix5334 = some suffix5470 := by decide +kernel

private theorem ok_root_1_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_6.l T5_4.l suffix5470 = some suffix5479 := by decide +kernel

private theorem ok_root_1_6_4_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.l suffix5480 = some suffix5513 := by decide +kernel

private theorem ok_root_1_6_4_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.r suffix5513 = some suffix5546 := by decide +kernel

private theorem ok_root_1_6_4_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.l suffix5546 = some suffix5579 := by decide +kernel

private theorem ok_root_1_6_4_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.r suffix5579 = some suffix5612 := by decide +kernel

private theorem ok_root_1_6_4_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.l suffix5612 = some suffix5613 := by decide +kernel

private theorem ok_root_1_6_4_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.r suffix5613 = some suffix5646 := by decide +kernel

private theorem ok_root_1_6_4_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.l suffix5646 = some suffix5647 := by decide +kernel

private theorem ok_root_1_6_4_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.r suffix5647 = some suffix5680 := by decide +kernel

private theorem ok_root_1_6_4_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.l suffix5680 = some suffix5681 := by decide +kernel

private theorem ok_root_1_6_4_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.r suffix5681 = some suffix5713 := by decide +kernel

private theorem ok_root_1_6_4_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.l suffix5713 = some suffix5714 := by decide +kernel

private theorem ok_root_1_6_4_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.r suffix5714 = some suffix5747 := by decide +kernel

private theorem ok_root_1_6_4_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.l suffix5747 = some suffix5748 := by decide +kernel

private theorem ok_root_1_6_4_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.r suffix5748 = some suffix5749 := by decide +kernel

private theorem ok_root_1_6_4_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.l suffix5749 = some suffix5750 := by decide +kernel

private theorem ok_root_1_6_4_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.r suffix5750 = some suffix5751 := by decide +kernel

private theorem ok_root_1_6_4_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.l suffix5751 = some suffix5784 := by decide +kernel

private theorem ok_root_1_6_4_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.r suffix5784 = some suffix5817 := by decide +kernel

private theorem ok_root_1_6_4_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.l suffix5817 = some suffix5850 := by decide +kernel

private theorem ok_root_1_6_4_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.r suffix5850 = some suffix5883 := by decide +kernel

private theorem ok_root_1_6_4_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.l suffix5883 = some suffix5911 := by decide +kernel

private theorem ok_root_1_6_4_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.r suffix5911 = some suffix5944 := by decide +kernel

private theorem ok_root_1_6_4_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.l suffix5944 = some suffix5974 := by decide +kernel

private theorem ok_root_1_6_4_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.r suffix5974 = some suffix6007 := by decide +kernel

private theorem ok_root_1_6_4_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.l suffix6007 = some suffix6008 := by decide +kernel

private theorem ok_root_1_6_4_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.r suffix6008 = some suffix6041 := by decide +kernel

private theorem ok_root_1_6_4_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.l suffix6041 = some suffix6042 := by decide +kernel

private theorem ok_root_1_6_4_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.r suffix6042 = some suffix6075 := by decide +kernel

private theorem ok_root_1_6_4_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.l suffix6075 = some suffix6076 := by decide +kernel

private theorem ok_root_1_6_4_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.r suffix6076 = some suffix6077 := by decide +kernel

private theorem ok_root_1_6_4_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.l suffix6077 = some suffix6078 := by decide +kernel

private theorem ok_root_1_6_4_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.r suffix6078 = some suffix6079 := by decide +kernel

private theorem ok_root_1_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_6.l T5_4.r suffix5479 = some suffix6079 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.r T4_6.l T5_4.r suffix5480 = some suffix6079
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5751)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_1_6_4_b13_b0
            · exact ok_root_1_6_4_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5579)
            · exact ok_root_1_6_4_b13_b2
            · exact ok_root_1_6_4_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5613)
            · exact ok_root_1_6_4_b13_b4
            · exact ok_root_1_6_4_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
            · exact ok_root_1_6_4_b13_b6
            · exact ok_root_1_6_4_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5747)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5681)
            · exact ok_root_1_6_4_b13_b8
            · exact ok_root_1_6_4_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5714)
            · exact ok_root_1_6_4_b13_b10
            · exact ok_root_1_6_4_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5748)
            · exact ok_root_1_6_4_b13_b12
            · exact ok_root_1_6_4_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5750)
            · exact ok_root_1_6_4_b13_b14
            · exact ok_root_1_6_4_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6007)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5784)
            · exact ok_root_1_6_4_b13_b16
            · exact ok_root_1_6_4_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5850)
            · exact ok_root_1_6_4_b13_b18
            · exact ok_root_1_6_4_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
            · exact ok_root_1_6_4_b13_b20
            · exact ok_root_1_6_4_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
            · exact ok_root_1_6_4_b13_b22
            · exact ok_root_1_6_4_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6008)
            · exact ok_root_1_6_4_b13_b24
            · exact ok_root_1_6_4_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6042)
            · exact ok_root_1_6_4_b13_b26
            · exact ok_root_1_6_4_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_1_6_4_b13_b28
            · exact ok_root_1_6_4_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6078)
            · exact ok_root_1_6_4_b13_b30
            · exact ok_root_1_6_4_b13_b31

private theorem ok_root_1_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_3.l T2_0.r T3_1.r T4_6.r T5_4.l suffix6079 = some suffix6084 := by decide +kernel

private theorem ok_root_1_6_4_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.l T5_4.r.l suffix6085 = some suffix6114 := by decide +kernel

private theorem ok_root_1_6_4_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.l T5_4.r.r suffix6114 = some suffix6147 := by decide +kernel

private theorem ok_root_1_6_4_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.r T5_4.r.l suffix6147 = some suffix6148 := by decide +kernel

private theorem ok_root_1_6_4_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.r T5_4.r.r suffix6148 = some suffix6172 := by decide +kernel

private theorem ok_root_1_6_4_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.l T5_4.r.l suffix6172 = some suffix6173 := by decide +kernel

private theorem ok_root_1_6_4_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.l T5_4.r.r suffix6173 = some suffix6205 := by decide +kernel

private theorem ok_root_1_6_4_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.r T5_4.r.l suffix6205 = some suffix6206 := by decide +kernel

private theorem ok_root_1_6_4_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.r T5_4.r.r suffix6206 = some suffix6207 := by decide +kernel

private theorem ok_root_1_6_4_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.l T5_4.r.l suffix6207 = some suffix6208 := by decide +kernel

private theorem ok_root_1_6_4_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.l T5_4.r.r suffix6208 = some suffix6235 := by decide +kernel

private theorem ok_root_1_6_4_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.r T5_4.r.l suffix6235 = some suffix6236 := by decide +kernel

private theorem ok_root_1_6_4_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.r T5_4.r.r suffix6236 = some suffix6237 := by decide +kernel

private theorem ok_root_1_6_4_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.l T5_4.r.l suffix6237 = some suffix6238 := by decide +kernel

private theorem ok_root_1_6_4_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.l T5_4.r.r suffix6238 = some suffix6239 := by decide +kernel

private theorem ok_root_1_6_4_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.r T5_4.r.l suffix6239 = some suffix6239 := by decide +kernel

private theorem ok_root_1_6_4_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.r T5_4.r.r suffix6239 = some suffix6240 := by decide +kernel

private theorem ok_root_1_6_4_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.l T5_4.r.l suffix6240 = some suffix6263 := by decide +kernel

private theorem ok_root_1_6_4_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.l T5_4.r.r suffix6263 = some suffix6296 := by decide +kernel

private theorem ok_root_1_6_4_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.r T5_4.r.l suffix6296 = some suffix6297 := by decide +kernel

private theorem ok_root_1_6_4_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.r T5_4.r.r suffix6297 = some suffix6318 := by decide +kernel

private theorem ok_root_1_6_4_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.l T5_4.r.l suffix6318 = some suffix6319 := by decide +kernel

private theorem ok_root_1_6_4_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.l T5_4.r.r suffix6319 = some suffix6352 := by decide +kernel

private theorem ok_root_1_6_4_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.r T5_4.r.l suffix6352 = some suffix6353 := by decide +kernel

private theorem ok_root_1_6_4_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.r T5_4.r.r suffix6353 = some suffix6354 := by decide +kernel

private theorem ok_root_1_6_4_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.l T5_4.r.l suffix6354 = some suffix6355 := by decide +kernel

private theorem ok_root_1_6_4_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.l T5_4.r.r suffix6355 = some suffix6388 := by decide +kernel

private theorem ok_root_1_6_4_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.r T5_4.r.l suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_1_6_4_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.r T5_4.r.r suffix6389 = some suffix6390 := by decide +kernel

private theorem ok_root_1_6_4_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.l T5_4.r.l suffix6390 = some suffix6391 := by decide +kernel

private theorem ok_root_1_6_4_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.l T5_4.r.r suffix6391 = some suffix6392 := by decide +kernel

private theorem ok_root_1_6_4_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.r T5_4.r.l suffix6392 = some suffix6393 := by decide +kernel

private theorem ok_root_1_6_4_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.r T5_4.r.r suffix6393 = some suffix6394 := by decide +kernel

private theorem ok_root_1_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_3.l T2_0.r T3_1.r T4_6.r T5_4.r suffix6084 = some suffix6394 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.r T4_6.r T5_4.r suffix6085 = some suffix6394
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6240)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_1_6_4_b15_b0
            · exact ok_root_1_6_4_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6148)
            · exact ok_root_1_6_4_b15_b2
            · exact ok_root_1_6_4_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
            · exact ok_root_1_6_4_b15_b4
            · exact ok_root_1_6_4_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6206)
            · exact ok_root_1_6_4_b15_b6
            · exact ok_root_1_6_4_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6208)
            · exact ok_root_1_6_4_b15_b8
            · exact ok_root_1_6_4_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
            · exact ok_root_1_6_4_b15_b10
            · exact ok_root_1_6_4_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6238)
            · exact ok_root_1_6_4_b15_b12
            · exact ok_root_1_6_4_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6239)
            · exact ok_root_1_6_4_b15_b14
            · exact ok_root_1_6_4_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6354)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
            · exact ok_root_1_6_4_b15_b16
            · exact ok_root_1_6_4_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6297)
            · exact ok_root_1_6_4_b15_b18
            · exact ok_root_1_6_4_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_1_6_4_b15_b20
            · exact ok_root_1_6_4_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6353)
            · exact ok_root_1_6_4_b15_b22
            · exact ok_root_1_6_4_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6355)
            · exact ok_root_1_6_4_b15_b24
            · exact ok_root_1_6_4_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
            · exact ok_root_1_6_4_b15_b26
            · exact ok_root_1_6_4_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6391)
            · exact ok_root_1_6_4_b15_b28
            · exact ok_root_1_6_4_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6393)
            · exact ok_root_1_6_4_b15_b30
            · exact ok_root_1_6_4_b15_b31

private theorem ok_root_1_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_6.l T5_4.l suffix6394 = some suffix6397 := by decide +kernel

private theorem ok_root_1_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_6.l T5_4.r suffix6397 = some suffix6526 := by decide +kernel

private theorem ok_root_1_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.l T4_6.r T5_4.l suffix6526 = some suffix6526 := by decide +kernel

private theorem ok_root_1_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.l T4_6.r T5_4.r suffix6526 = some suffix6535 := by decide +kernel

private theorem ok_root_1_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_6.l T5_4.l suffix6535 = some suffix6542 := by decide +kernel

private theorem ok_root_1_6_4_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix6543 = some suffix6562 := by decide +kernel

private theorem ok_root_1_6_4_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix6562 = some suffix6587 := by decide +kernel

private theorem ok_root_1_6_4_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix6587 = some suffix6590 := by decide +kernel

private theorem ok_root_1_6_4_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix6590 = some suffix6603 := by decide +kernel

private theorem ok_root_1_6_4_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix6603 = some suffix6610 := by decide +kernel

private theorem ok_root_1_6_4_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix6610 = some suffix6611 := by decide +kernel

private theorem ok_root_1_6_4_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix6611 = some suffix6613 := by decide +kernel

private theorem ok_root_1_6_4_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix6613 = some suffix6614 := by decide +kernel

private theorem ok_root_1_6_4_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix6614 = some suffix6639 := by decide +kernel

private theorem ok_root_1_6_4_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix6639 = some suffix6672 := by decide +kernel

private theorem ok_root_1_6_4_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix6672 = some suffix6693 := by decide +kernel

private theorem ok_root_1_6_4_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix6693 = some suffix6726 := by decide +kernel

private theorem ok_root_1_6_4_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix6726 = some suffix6747 := by decide +kernel

private theorem ok_root_1_6_4_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix6747 = some suffix6780 := by decide +kernel

private theorem ok_root_1_6_4_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix6780 = some suffix6795 := by decide +kernel

private theorem ok_root_1_6_4_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix6795 = some suffix6827 := by decide +kernel

private theorem ok_root_1_6_4_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.l suffix6827 = some suffix6828 := by decide +kernel

private theorem ok_root_1_6_4_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.l T3_1.r.l T4_6.l.l T5_4.r.r suffix6828 = some suffix6829 := by decide +kernel

private theorem ok_root_1_6_4_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.l suffix6829 = some suffix6829 := by decide +kernel

private theorem ok_root_1_6_4_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.l T3_1.r.l T4_6.l.r T5_4.r.r suffix6829 = some suffix6829 := by decide +kernel

private theorem ok_root_1_6_4_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.l suffix6829 = some suffix6829 := by decide +kernel

private theorem ok_root_1_6_4_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.l T3_1.r.r T4_6.l.l T5_4.r.r suffix6829 = some suffix6830 := by decide +kernel

private theorem ok_root_1_6_4_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.l suffix6830 = some suffix6830 := by decide +kernel

private theorem ok_root_1_6_4_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.l T3_1.r.r T4_6.l.r T5_4.r.r suffix6830 = some suffix6830 := by decide +kernel

private theorem ok_root_1_6_4_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.l suffix6830 = some suffix6831 := by decide +kernel

private theorem ok_root_1_6_4_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.r T3_1.r.l T4_6.l.l T5_4.r.r suffix6831 = some suffix6849 := by decide +kernel

private theorem ok_root_1_6_4_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.l suffix6849 = some suffix6850 := by decide +kernel

private theorem ok_root_1_6_4_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.r T3_1.r.l T4_6.l.r T5_4.r.r suffix6850 = some suffix6859 := by decide +kernel

private theorem ok_root_1_6_4_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.l suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_1_6_4_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.r T3_1.r.r T4_6.l.l T5_4.r.r suffix6860 = some suffix6861 := by decide +kernel

private theorem ok_root_1_6_4_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.l suffix6861 = some suffix6862 := by decide +kernel

private theorem ok_root_1_6_4_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.l.r T3_1.r.r T4_6.l.r T5_4.r.r suffix6862 = some suffix6863 := by decide +kernel

private theorem ok_root_1_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_6.l T5_4.r suffix6542 = some suffix6863 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_0.l T3_1.r T4_6.l T5_4.r suffix6543 = some suffix6863
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6827)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6614)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6562)
            · exact ok_root_1_6_4_b21_b0
            · exact ok_root_1_6_4_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6590)
            · exact ok_root_1_6_4_b21_b2
            · exact ok_root_1_6_4_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6610)
            · exact ok_root_1_6_4_b21_b4
            · exact ok_root_1_6_4_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6613)
            · exact ok_root_1_6_4_b21_b6
            · exact ok_root_1_6_4_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
            · exact ok_root_1_6_4_b21_b8
            · exact ok_root_1_6_4_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6693)
            · exact ok_root_1_6_4_b21_b10
            · exact ok_root_1_6_4_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6747)
            · exact ok_root_1_6_4_b21_b12
            · exact ok_root_1_6_4_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6795)
            · exact ok_root_1_6_4_b21_b14
            · exact ok_root_1_6_4_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
            · exact ok_root_1_6_4_b21_b16
            · exact ok_root_1_6_4_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_1_6_4_b21_b18
            · exact ok_root_1_6_4_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_1_6_4_b21_b20
            · exact ok_root_1_6_4_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
            · exact ok_root_1_6_4_b21_b22
            · exact ok_root_1_6_4_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6831)
            · exact ok_root_1_6_4_b21_b24
            · exact ok_root_1_6_4_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
            · exact ok_root_1_6_4_b21_b26
            · exact ok_root_1_6_4_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_1_6_4_b21_b28
            · exact ok_root_1_6_4_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6862)
            · exact ok_root_1_6_4_b21_b30
            · exact ok_root_1_6_4_b21_b31

private theorem ok_root_1_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_3.r T2_0.l T3_1.r T4_6.r T5_4.l suffix6863 = some suffix6864 := by decide +kernel

private theorem ok_root_1_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_3.r T2_0.l T3_1.r T4_6.r T5_4.r suffix6864 = some suffix6899 := by decide +kernel

private theorem ok_root_1_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_6.l T5_4.l suffix6899 = some suffix6900 := by decide +kernel

private theorem ok_root_1_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_6.l T5_4.r suffix6900 = some suffix7030 := by decide +kernel

private theorem ok_root_1_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.l T4_6.r T5_4.l suffix7030 = some suffix7030 := by decide +kernel

private theorem ok_root_1_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.l T4_6.r T5_4.r suffix7030 = some suffix7045 := by decide +kernel

private theorem ok_root_1_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_6.l T5_4.l suffix7045 = some suffix7046 := by decide +kernel

private theorem ok_root_1_6_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.l suffix7047 = some suffix7067 := by decide +kernel

private theorem ok_root_1_6_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.r suffix7067 = some suffix7100 := by decide +kernel

private theorem ok_root_1_6_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.l suffix7100 = some suffix7119 := by decide +kernel

private theorem ok_root_1_6_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.r suffix7119 = some suffix7152 := by decide +kernel

private theorem ok_root_1_6_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.l suffix7152 = some suffix7153 := by decide +kernel

private theorem ok_root_1_6_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.r suffix7153 = some suffix7185 := by decide +kernel

private theorem ok_root_1_6_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.l suffix7185 = some suffix7186 := by decide +kernel

private theorem ok_root_1_6_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.r suffix7186 = some suffix7219 := by decide +kernel

private theorem ok_root_1_6_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.l suffix7219 = some suffix7220 := by decide +kernel

private theorem ok_root_1_6_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.r suffix7220 = some suffix7247 := by decide +kernel

private theorem ok_root_1_6_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.l suffix7247 = some suffix7248 := by decide +kernel

private theorem ok_root_1_6_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.r suffix7248 = some suffix7279 := by decide +kernel

private theorem ok_root_1_6_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.l suffix7279 = some suffix7280 := by decide +kernel

private theorem ok_root_1_6_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.r suffix7280 = some suffix7281 := by decide +kernel

private theorem ok_root_1_6_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.l suffix7281 = some suffix7282 := by decide +kernel

private theorem ok_root_1_6_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.r suffix7282 = some suffix7283 := by decide +kernel

private theorem ok_root_1_6_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.l suffix7283 = some suffix7284 := by decide +kernel

private theorem ok_root_1_6_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.l T5_4.r.r suffix7284 = some suffix7305 := by decide +kernel

private theorem ok_root_1_6_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.l suffix7305 = some suffix7306 := by decide +kernel

private theorem ok_root_1_6_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.r T5_4.r.r suffix7306 = some suffix7323 := by decide +kernel

private theorem ok_root_1_6_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.l suffix7323 = some suffix7324 := by decide +kernel

private theorem ok_root_1_6_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.l T5_4.r.r suffix7324 = some suffix7337 := by decide +kernel

private theorem ok_root_1_6_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.l suffix7337 = some suffix7338 := by decide +kernel

private theorem ok_root_1_6_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.r T5_4.r.r suffix7338 = some suffix7357 := by decide +kernel

private theorem ok_root_1_6_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.l suffix7357 = some suffix7357 := by decide +kernel

private theorem ok_root_1_6_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.l T5_4.r.r suffix7357 = some suffix7363 := by decide +kernel

private theorem ok_root_1_6_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.l suffix7363 = some suffix7363 := by decide +kernel

private theorem ok_root_1_6_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.r T5_4.r.r suffix7363 = some suffix7370 := by decide +kernel

private theorem ok_root_1_6_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.l suffix7370 = some suffix7370 := by decide +kernel

private theorem ok_root_1_6_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.l T5_4.r.r suffix7370 = some suffix7371 := by decide +kernel

private theorem ok_root_1_6_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.l suffix7371 = some suffix7371 := by decide +kernel

private theorem ok_root_1_6_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.r T5_4.r.r suffix7371 = some suffix7372 := by decide +kernel

private theorem ok_root_1_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_6.l T5_4.r suffix7046 = some suffix7372 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_0.r T3_1.r T4_6.l T5_4.r suffix7047 = some suffix7372
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7283)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7067)
            · exact ok_root_1_6_4_b29_b0
            · exact ok_root_1_6_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7119)
            · exact ok_root_1_6_4_b29_b2
            · exact ok_root_1_6_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7153)
            · exact ok_root_1_6_4_b29_b4
            · exact ok_root_1_6_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7186)
            · exact ok_root_1_6_4_b29_b6
            · exact ok_root_1_6_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7279)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7220)
            · exact ok_root_1_6_4_b29_b8
            · exact ok_root_1_6_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
            · exact ok_root_1_6_4_b29_b10
            · exact ok_root_1_6_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7280)
            · exact ok_root_1_6_4_b29_b12
            · exact ok_root_1_6_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7282)
            · exact ok_root_1_6_4_b29_b14
            · exact ok_root_1_6_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
            · exact ok_root_1_6_4_b29_b16
            · exact ok_root_1_6_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_1_6_4_b29_b18
            · exact ok_root_1_6_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_1_6_4_b29_b20
            · exact ok_root_1_6_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7338)
            · exact ok_root_1_6_4_b29_b22
            · exact ok_root_1_6_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_1_6_4_b29_b24
            · exact ok_root_1_6_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_1_6_4_b29_b26
            · exact ok_root_1_6_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
            · exact ok_root_1_6_4_b29_b28
            · exact ok_root_1_6_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
            · exact ok_root_1_6_4_b29_b30
            · exact ok_root_1_6_4_b29_b31

private theorem ok_root_1_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_3.r T2_0.r T3_1.r T4_6.r T5_4.l suffix7372 = some suffix7373 := by decide +kernel

private theorem ok_root_1_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_3.r T2_0.r T3_1.r T4_6.r T5_4.r suffix7373 = some suffix7472 := by decide +kernel

private theorem ok_root_1_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_4.v) T1_3 T2_0 T3_1 T4_6 T5_4 suffix2753 = some suffix7472 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_6 T5_4 suffix2754 = some suffix7472
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6394)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4925)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2886)
            · exact ok_root_1_6_4_b0
            · exact ok_root_1_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3404)
            · exact ok_root_1_6_4_b2
            · exact ok_root_1_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
            · exact ok_root_1_6_4_b4
            · exact ok_root_1_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4688)
            · exact ok_root_1_6_4_b6
            · exact ok_root_1_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
            · exact ok_root_1_6_4_b8
            · exact ok_root_1_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5334)
            · exact ok_root_1_6_4_b10
            · exact ok_root_1_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_1_6_4_b12
            · exact ok_root_1_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6084)
            · exact ok_root_1_6_4_b14
            · exact ok_root_1_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6535)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6397)
            · exact ok_root_1_6_4_b16
            · exact ok_root_1_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
            · exact ok_root_1_6_4_b18
            · exact ok_root_1_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6542)
            · exact ok_root_1_6_4_b20
            · exact ok_root_1_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6864)
            · exact ok_root_1_6_4_b22
            · exact ok_root_1_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6900)
            · exact ok_root_1_6_4_b24
            · exact ok_root_1_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_1_6_4_b26
            · exact ok_root_1_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
            · exact ok_root_1_6_4_b28
            · exact ok_root_1_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
            · exact ok_root_1_6_4_b30
            · exact ok_root_1_6_4_b31

private theorem ok_root_1_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_5.l suffix7473 = some suffix7630 := by decide +kernel

private theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.l T5_5.r suffix7630 = some suffix7631 := by decide +kernel

private theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.l suffix7631 = some suffix7706 := by decide +kernel

private theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.l T4_6.r T5_5.r suffix7706 = some suffix7707 := by decide +kernel

private theorem ok_root_1_6_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix7708 = some suffix7709 := by decide +kernel

private theorem ok_root_1_6_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix7709 = some suffix7710 := by decide +kernel

private theorem ok_root_1_6_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix7710 = some suffix7711 := by decide +kernel

private theorem ok_root_1_6_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix7711 = some suffix7712 := by decide +kernel

private theorem ok_root_1_6_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix7712 = some suffix7713 := by decide +kernel

private theorem ok_root_1_6_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix7713 = some suffix7713 := by decide +kernel

private theorem ok_root_1_6_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix7713 = some suffix7714 := by decide +kernel

private theorem ok_root_1_6_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix7714 = some suffix7714 := by decide +kernel

private theorem ok_root_1_6_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix7714 = some suffix7747 := by decide +kernel

private theorem ok_root_1_6_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix7747 = some suffix7748 := by decide +kernel

private theorem ok_root_1_6_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix7748 = some suffix7781 := by decide +kernel

private theorem ok_root_1_6_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix7781 = some suffix7782 := by decide +kernel

private theorem ok_root_1_6_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix7782 = some suffix7807 := by decide +kernel

private theorem ok_root_1_6_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix7807 = some suffix7808 := by decide +kernel

private theorem ok_root_1_6_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix7808 = some suffix7839 := by decide +kernel

private theorem ok_root_1_6_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix7839 = some suffix7840 := by decide +kernel

private theorem ok_root_1_6_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix7840 = some suffix7841 := by decide +kernel

private theorem ok_root_1_6_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix7841 = some suffix7842 := by decide +kernel

private theorem ok_root_1_6_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix7842 = some suffix7843 := by decide +kernel

private theorem ok_root_1_6_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix7843 = some suffix7844 := by decide +kernel

private theorem ok_root_1_6_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix7844 = some suffix7845 := by decide +kernel

private theorem ok_root_1_6_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix7845 = some suffix7845 := by decide +kernel

private theorem ok_root_1_6_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix7845 = some suffix7846 := by decide +kernel

private theorem ok_root_1_6_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix7846 = some suffix7846 := by decide +kernel

private theorem ok_root_1_6_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix7846 = some suffix7879 := by decide +kernel

private theorem ok_root_1_6_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix7879 = some suffix7880 := by decide +kernel

private theorem ok_root_1_6_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix7880 = some suffix7913 := by decide +kernel

private theorem ok_root_1_6_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix7913 = some suffix7914 := by decide +kernel

private theorem ok_root_1_6_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.l suffix7914 = some suffix7947 := by decide +kernel

private theorem ok_root_1_6_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.l T5_5.l.r suffix7947 = some suffix7948 := by decide +kernel

private theorem ok_root_1_6_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.l suffix7948 = some suffix7981 := by decide +kernel

private theorem ok_root_1_6_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_6.l.r T5_5.l.r suffix7981 = some suffix7982 := by decide +kernel

private theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.l suffix7707 = some suffix7982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.l suffix7708 = some suffix7982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7840)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7712)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_1_6_5_b4_b0
            · exact ok_root_1_6_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7711)
            · exact ok_root_1_6_5_b4_b2
            · exact ok_root_1_6_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7713)
            · exact ok_root_1_6_5_b4_b4
            · exact ok_root_1_6_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7714)
            · exact ok_root_1_6_5_b4_b6
            · exact ok_root_1_6_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7747)
            · exact ok_root_1_6_5_b4_b8
            · exact ok_root_1_6_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7781)
            · exact ok_root_1_6_5_b4_b10
            · exact ok_root_1_6_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7807)
            · exact ok_root_1_6_5_b4_b12
            · exact ok_root_1_6_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7839)
            · exact ok_root_1_6_5_b4_b14
            · exact ok_root_1_6_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_1_6_5_b4_b16
            · exact ok_root_1_6_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7843)
            · exact ok_root_1_6_5_b4_b18
            · exact ok_root_1_6_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
            · exact ok_root_1_6_5_b4_b20
            · exact ok_root_1_6_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7846)
            · exact ok_root_1_6_5_b4_b22
            · exact ok_root_1_6_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7879)
            · exact ok_root_1_6_5_b4_b24
            · exact ok_root_1_6_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7913)
            · exact ok_root_1_6_5_b4_b26
            · exact ok_root_1_6_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_1_6_5_b4_b28
            · exact ok_root_1_6_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
            · exact ok_root_1_6_5_b4_b30
            · exact ok_root_1_6_5_b4_b31

private theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.l T5_5.r suffix7982 = some suffix7983 := by decide +kernel

private theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.l suffix7983 = some suffix8117 := by decide +kernel

private theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.l T3_1.r T4_6.r T5_5.r suffix8117 = some suffix8118 := by decide +kernel

private theorem ok_root_1_6_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix8119 = some suffix8120 := by decide +kernel

private theorem ok_root_1_6_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix8120 = some suffix8121 := by decide +kernel

private theorem ok_root_1_6_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix8121 = some suffix8122 := by decide +kernel

private theorem ok_root_1_6_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix8122 = some suffix8123 := by decide +kernel

private theorem ok_root_1_6_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix8123 = some suffix8156 := by decide +kernel

private theorem ok_root_1_6_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix8156 = some suffix8184 := by decide +kernel

private theorem ok_root_1_6_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix8184 = some suffix8217 := by decide +kernel

private theorem ok_root_1_6_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix8217 = some suffix8250 := by decide +kernel

private theorem ok_root_1_6_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix8250 = some suffix8251 := by decide +kernel

private theorem ok_root_1_6_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix8251 = some suffix8252 := by decide +kernel

private theorem ok_root_1_6_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix8252 = some suffix8253 := by decide +kernel

private theorem ok_root_1_6_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix8253 = some suffix8254 := by decide +kernel

private theorem ok_root_1_6_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix8254 = some suffix8284 := by decide +kernel

private theorem ok_root_1_6_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix8284 = some suffix8300 := by decide +kernel

private theorem ok_root_1_6_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix8300 = some suffix8333 := by decide +kernel

private theorem ok_root_1_6_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix8333 = some suffix8365 := by decide +kernel

private theorem ok_root_1_6_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix8365 = some suffix8366 := by decide +kernel

private theorem ok_root_1_6_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix8366 = some suffix8367 := by decide +kernel

private theorem ok_root_1_6_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix8367 = some suffix8368 := by decide +kernel

private theorem ok_root_1_6_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_1_6_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix8369 = some suffix8402 := by decide +kernel

private theorem ok_root_1_6_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix8402 = some suffix8435 := by decide +kernel

private theorem ok_root_1_6_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix8435 = some suffix8468 := by decide +kernel

private theorem ok_root_1_6_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix8468 = some suffix8501 := by decide +kernel

private theorem ok_root_1_6_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix8501 = some suffix8502 := by decide +kernel

private theorem ok_root_1_6_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix8502 = some suffix8503 := by decide +kernel

private theorem ok_root_1_6_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix8503 = some suffix8504 := by decide +kernel

private theorem ok_root_1_6_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix8504 = some suffix8505 := by decide +kernel

private theorem ok_root_1_6_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix8505 = some suffix8538 := by decide +kernel

private theorem ok_root_1_6_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix8538 = some suffix8567 := by decide +kernel

private theorem ok_root_1_6_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix8567 = some suffix8600 := by decide +kernel

private theorem ok_root_1_6_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix8600 = some suffix8633 := by decide +kernel

private theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.l suffix8118 = some suffix8633 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.l suffix8119 = some suffix8633
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8120)
            · exact ok_root_1_6_5_b8_b0
            · exact ok_root_1_6_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8122)
            · exact ok_root_1_6_5_b8_b2
            · exact ok_root_1_6_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8156)
            · exact ok_root_1_6_5_b8_b4
            · exact ok_root_1_6_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8217)
            · exact ok_root_1_6_5_b8_b6
            · exact ok_root_1_6_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
            · exact ok_root_1_6_5_b8_b8
            · exact ok_root_1_6_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8253)
            · exact ok_root_1_6_5_b8_b10
            · exact ok_root_1_6_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_1_6_5_b8_b12
            · exact ok_root_1_6_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8333)
            · exact ok_root_1_6_5_b8_b14
            · exact ok_root_1_6_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8366)
            · exact ok_root_1_6_5_b8_b16
            · exact ok_root_1_6_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_1_6_5_b8_b18
            · exact ok_root_1_6_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_1_6_5_b8_b20
            · exact ok_root_1_6_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8468)
            · exact ok_root_1_6_5_b8_b22
            · exact ok_root_1_6_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8502)
            · exact ok_root_1_6_5_b8_b24
            · exact ok_root_1_6_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8504)
            · exact ok_root_1_6_5_b8_b26
            · exact ok_root_1_6_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
            · exact ok_root_1_6_5_b8_b28
            · exact ok_root_1_6_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8600)
            · exact ok_root_1_6_5_b8_b30
            · exact ok_root_1_6_5_b8_b31

private theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.l T5_5.r suffix8633 = some suffix8643 := by decide +kernel

private theorem ok_root_1_6_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l suffix8644 = some suffix8645 := by decide +kernel

private theorem ok_root_1_6_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r suffix8645 = some suffix8646 := by decide +kernel

private theorem ok_root_1_6_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_1_6_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r suffix8647 = some suffix8648 := by decide +kernel

private theorem ok_root_1_6_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l suffix8648 = some suffix8681 := by decide +kernel

private theorem ok_root_1_6_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r suffix8681 = some suffix8712 := by decide +kernel

private theorem ok_root_1_6_5_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l suffix8712 = some suffix8737 := by decide +kernel

private theorem ok_root_1_6_5_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r suffix8737 = some suffix8749 := by decide +kernel

private theorem ok_root_1_6_5_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_1_6_5_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r suffix8750 = some suffix8751 := by decide +kernel

private theorem ok_root_1_6_5_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l suffix8751 = some suffix8752 := by decide +kernel

private theorem ok_root_1_6_5_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r suffix8752 = some suffix8753 := by decide +kernel

private theorem ok_root_1_6_5_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l suffix8753 = some suffix8786 := by decide +kernel

private theorem ok_root_1_6_5_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r suffix8786 = some suffix8818 := by decide +kernel

private theorem ok_root_1_6_5_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l suffix8818 = some suffix8819 := by decide +kernel

private theorem ok_root_1_6_5_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r suffix8819 = some suffix8839 := by decide +kernel

private theorem ok_root_1_6_5_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.l suffix8839 = some suffix8840 := by decide +kernel

private theorem ok_root_1_6_5_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.l T5_5.l.r suffix8840 = some suffix8841 := by decide +kernel

private theorem ok_root_1_6_5_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.l suffix8841 = some suffix8842 := by decide +kernel

private theorem ok_root_1_6_5_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.l T4_6.r.r T5_5.l.r suffix8842 = some suffix8842 := by decide +kernel

private theorem ok_root_1_6_5_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.l suffix8842 = some suffix8875 := by decide +kernel

private theorem ok_root_1_6_5_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.l T5_5.l.r suffix8875 = some suffix8905 := by decide +kernel

private theorem ok_root_1_6_5_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.l suffix8905 = some suffix8906 := by decide +kernel

private theorem ok_root_1_6_5_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.l.r T4_6.r.r T5_5.l.r suffix8906 = some suffix8907 := by decide +kernel

private theorem ok_root_1_6_5_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.l suffix8907 = some suffix8908 := by decide +kernel

private theorem ok_root_1_6_5_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.l T5_5.l.r suffix8908 = some suffix8909 := by decide +kernel

private theorem ok_root_1_6_5_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.l suffix8909 = some suffix8910 := by decide +kernel

private theorem ok_root_1_6_5_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.l T4_6.r.r T5_5.l.r suffix8910 = some suffix8911 := by decide +kernel

private theorem ok_root_1_6_5_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.l suffix8911 = some suffix8944 := by decide +kernel

private theorem ok_root_1_6_5_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.l T5_5.l.r suffix8944 = some suffix8977 := by decide +kernel

private theorem ok_root_1_6_5_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.l suffix8977 = some suffix8999 := by decide +kernel

private theorem ok_root_1_6_5_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.l.r T4_6.r.r T5_5.l.r suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.l suffix8643 = some suffix9000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.l suffix8644 = some suffix9000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8645)
            · exact ok_root_1_6_5_b10_b0
            · exact ok_root_1_6_5_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_1_6_5_b10_b2
            · exact ok_root_1_6_5_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
            · exact ok_root_1_6_5_b10_b4
            · exact ok_root_1_6_5_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8737)
            · exact ok_root_1_6_5_b10_b6
            · exact ok_root_1_6_5_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_1_6_5_b10_b8
            · exact ok_root_1_6_5_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
            · exact ok_root_1_6_5_b10_b10
            · exact ok_root_1_6_5_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
            · exact ok_root_1_6_5_b10_b12
            · exact ok_root_1_6_5_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_1_6_5_b10_b14
            · exact ok_root_1_6_5_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8840)
            · exact ok_root_1_6_5_b10_b16
            · exact ok_root_1_6_5_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_1_6_5_b10_b18
            · exact ok_root_1_6_5_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
            · exact ok_root_1_6_5_b10_b20
            · exact ok_root_1_6_5_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8906)
            · exact ok_root_1_6_5_b10_b22
            · exact ok_root_1_6_5_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8908)
            · exact ok_root_1_6_5_b10_b24
            · exact ok_root_1_6_5_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8910)
            · exact ok_root_1_6_5_b10_b26
            · exact ok_root_1_6_5_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
            · exact ok_root_1_6_5_b10_b28
            · exact ok_root_1_6_5_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_1_6_5_b10_b30
            · exact ok_root_1_6_5_b10_b31

private theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.l T4_6.r T5_5.r suffix9000 = some suffix9010 := by decide +kernel

private theorem ok_root_1_6_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix9011 = some suffix9044 := by decide +kernel

private theorem ok_root_1_6_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix9044 = some suffix9072 := by decide +kernel

private theorem ok_root_1_6_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix9072 = some suffix9105 := by decide +kernel

private theorem ok_root_1_6_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix9105 = some suffix9138 := by decide +kernel

private theorem ok_root_1_6_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix9138 = some suffix9169 := by decide +kernel

private theorem ok_root_1_6_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix9169 = some suffix9170 := by decide +kernel

private theorem ok_root_1_6_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix9170 = some suffix9203 := by decide +kernel

private theorem ok_root_1_6_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix9203 = some suffix9227 := by decide +kernel

private theorem ok_root_1_6_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix9227 = some suffix9260 := by decide +kernel

private theorem ok_root_1_6_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix9260 = some suffix9284 := by decide +kernel

private theorem ok_root_1_6_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix9284 = some suffix9317 := by decide +kernel

private theorem ok_root_1_6_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix9317 = some suffix9350 := by decide +kernel

private theorem ok_root_1_6_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix9350 = some suffix9373 := by decide +kernel

private theorem ok_root_1_6_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix9373 = some suffix9383 := by decide +kernel

private theorem ok_root_1_6_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix9383 = some suffix9416 := by decide +kernel

private theorem ok_root_1_6_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix9416 = some suffix9436 := by decide +kernel

private theorem ok_root_1_6_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix9436 = some suffix9469 := by decide +kernel

private theorem ok_root_1_6_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix9469 = some suffix9502 := by decide +kernel

private theorem ok_root_1_6_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix9502 = some suffix9535 := by decide +kernel

private theorem ok_root_1_6_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix9535 = some suffix9568 := by decide +kernel

private theorem ok_root_1_6_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix9568 = some suffix9601 := by decide +kernel

private theorem ok_root_1_6_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix9601 = some suffix9630 := by decide +kernel

private theorem ok_root_1_6_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix9630 = some suffix9663 := by decide +kernel

private theorem ok_root_1_6_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix9663 = some suffix9696 := by decide +kernel

private theorem ok_root_1_6_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix9696 = some suffix9729 := by decide +kernel

private theorem ok_root_1_6_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix9729 = some suffix9762 := by decide +kernel

private theorem ok_root_1_6_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix9762 = some suffix9795 := by decide +kernel

private theorem ok_root_1_6_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix9795 = some suffix9828 := by decide +kernel

private theorem ok_root_1_6_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix9828 = some suffix9861 := by decide +kernel

private theorem ok_root_1_6_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix9861 = some suffix9890 := by decide +kernel

private theorem ok_root_1_6_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix9890 = some suffix9923 := by decide +kernel

private theorem ok_root_1_6_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix9923 = some suffix9956 := by decide +kernel

private theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_6.l T5_5.l suffix9010 = some suffix9956 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.r T4_6.l T5_5.l suffix9011 = some suffix9956
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9436)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9044)
            · exact ok_root_1_6_5_b12_b0
            · exact ok_root_1_6_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
            · exact ok_root_1_6_5_b12_b2
            · exact ok_root_1_6_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9169)
            · exact ok_root_1_6_5_b12_b4
            · exact ok_root_1_6_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9203)
            · exact ok_root_1_6_5_b12_b6
            · exact ok_root_1_6_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_1_6_5_b12_b8
            · exact ok_root_1_6_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_1_6_5_b12_b10
            · exact ok_root_1_6_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9373)
            · exact ok_root_1_6_5_b12_b12
            · exact ok_root_1_6_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9416)
            · exact ok_root_1_6_5_b12_b14
            · exact ok_root_1_6_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9469)
            · exact ok_root_1_6_5_b12_b16
            · exact ok_root_1_6_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_1_6_5_b12_b18
            · exact ok_root_1_6_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9601)
            · exact ok_root_1_6_5_b12_b20
            · exact ok_root_1_6_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9663)
            · exact ok_root_1_6_5_b12_b22
            · exact ok_root_1_6_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9729)
            · exact ok_root_1_6_5_b12_b24
            · exact ok_root_1_6_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9795)
            · exact ok_root_1_6_5_b12_b26
            · exact ok_root_1_6_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9861)
            · exact ok_root_1_6_5_b12_b28
            · exact ok_root_1_6_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9923)
            · exact ok_root_1_6_5_b12_b30
            · exact ok_root_1_6_5_b12_b31

private theorem ok_root_1_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_6.l T5_5.r suffix9956 = some suffix10035 := by decide +kernel

private theorem ok_root_1_6_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.l suffix10036 = some suffix10069 := by decide +kernel

private theorem ok_root_1_6_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.r suffix10069 = some suffix10102 := by decide +kernel

private theorem ok_root_1_6_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.l suffix10102 = some suffix10135 := by decide +kernel

private theorem ok_root_1_6_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.r suffix10135 = some suffix10158 := by decide +kernel

private theorem ok_root_1_6_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.l suffix10158 = some suffix10191 := by decide +kernel

private theorem ok_root_1_6_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.r suffix10191 = some suffix10215 := by decide +kernel

private theorem ok_root_1_6_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.l suffix10215 = some suffix10216 := by decide +kernel

private theorem ok_root_1_6_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.r suffix10216 = some suffix10217 := by decide +kernel

private theorem ok_root_1_6_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.l suffix10217 = some suffix10250 := by decide +kernel

private theorem ok_root_1_6_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.r suffix10250 = some suffix10283 := by decide +kernel

private theorem ok_root_1_6_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.l suffix10283 = some suffix10313 := by decide +kernel

private theorem ok_root_1_6_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.r suffix10313 = some suffix10342 := by decide +kernel

private theorem ok_root_1_6_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.l suffix10342 = some suffix10374 := by decide +kernel

private theorem ok_root_1_6_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.r suffix10374 = some suffix10402 := by decide +kernel

private theorem ok_root_1_6_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.l suffix10402 = some suffix10403 := by decide +kernel

private theorem ok_root_1_6_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.r suffix10403 = some suffix10404 := by decide +kernel

private theorem ok_root_1_6_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.l suffix10404 = some suffix10437 := by decide +kernel

private theorem ok_root_1_6_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.r suffix10437 = some suffix10470 := by decide +kernel

private theorem ok_root_1_6_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.l suffix10470 = some suffix10502 := by decide +kernel

private theorem ok_root_1_6_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.r suffix10502 = some suffix10528 := by decide +kernel

private theorem ok_root_1_6_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.l suffix10528 = some suffix10561 := by decide +kernel

private theorem ok_root_1_6_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.r suffix10561 = some suffix10594 := by decide +kernel

private theorem ok_root_1_6_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.l suffix10594 = some suffix10595 := by decide +kernel

private theorem ok_root_1_6_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.r suffix10595 = some suffix10596 := by decide +kernel

private theorem ok_root_1_6_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.l suffix10596 = some suffix10629 := by decide +kernel

private theorem ok_root_1_6_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.r suffix10629 = some suffix10662 := by decide +kernel

private theorem ok_root_1_6_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.l suffix10662 = some suffix10695 := by decide +kernel

private theorem ok_root_1_6_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.r suffix10695 = some suffix10728 := by decide +kernel

private theorem ok_root_1_6_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.l suffix10728 = some suffix10761 := by decide +kernel

private theorem ok_root_1_6_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.r suffix10761 = some suffix10794 := by decide +kernel

private theorem ok_root_1_6_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.l suffix10794 = some suffix10795 := by decide +kernel

private theorem ok_root_1_6_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.r suffix10795 = some suffix10828 := by decide +kernel

private theorem ok_root_1_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_0.r T3_1.r T4_6.r T5_5.l suffix10035 = some suffix10828 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.r T3_1.r T4_6.r T5_5.l suffix10036 = some suffix10828
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10404)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10217)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10069)
            · exact ok_root_1_6_5_b14_b0
            · exact ok_root_1_6_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10135)
            · exact ok_root_1_6_5_b14_b2
            · exact ok_root_1_6_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10191)
            · exact ok_root_1_6_5_b14_b4
            · exact ok_root_1_6_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10216)
            · exact ok_root_1_6_5_b14_b6
            · exact ok_root_1_6_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10250)
            · exact ok_root_1_6_5_b14_b8
            · exact ok_root_1_6_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10313)
            · exact ok_root_1_6_5_b14_b10
            · exact ok_root_1_6_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10374)
            · exact ok_root_1_6_5_b14_b12
            · exact ok_root_1_6_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
            · exact ok_root_1_6_5_b14_b14
            · exact ok_root_1_6_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10596)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10437)
            · exact ok_root_1_6_5_b14_b16
            · exact ok_root_1_6_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10502)
            · exact ok_root_1_6_5_b14_b18
            · exact ok_root_1_6_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10561)
            · exact ok_root_1_6_5_b14_b20
            · exact ok_root_1_6_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10595)
            · exact ok_root_1_6_5_b14_b22
            · exact ok_root_1_6_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10629)
            · exact ok_root_1_6_5_b14_b24
            · exact ok_root_1_6_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10695)
            · exact ok_root_1_6_5_b14_b26
            · exact ok_root_1_6_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10761)
            · exact ok_root_1_6_5_b14_b28
            · exact ok_root_1_6_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10795)
            · exact ok_root_1_6_5_b14_b30
            · exact ok_root_1_6_5_b14_b31

private theorem ok_root_1_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_0.r T3_1.r T4_6.r T5_5.r suffix10828 = some suffix10930 := by decide +kernel

private theorem ok_root_1_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_6.l T5_5.l suffix10930 = some suffix11009 := by decide +kernel

private theorem ok_root_1_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_6.l T5_5.r suffix11009 = some suffix11010 := by decide +kernel

private theorem ok_root_1_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.l T4_6.r T5_5.l suffix11010 = some suffix11013 := by decide +kernel

private theorem ok_root_1_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.l T4_6.r T5_5.r suffix11013 = some suffix11013 := by decide +kernel

private theorem ok_root_1_6_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_6.l T5_5.l suffix11013 = some suffix11199 := by decide +kernel

private theorem ok_root_1_6_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_6.l T5_5.r suffix11199 = some suffix11202 := by decide +kernel

private theorem ok_root_1_6_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_0.l T3_1.r T4_6.r T5_5.l suffix11202 = some suffix11234 := by decide +kernel

private theorem ok_root_1_6_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_0.l T3_1.r T4_6.r T5_5.r suffix11234 = some suffix11235 := by decide +kernel

private theorem ok_root_1_6_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix11236 = some suffix11237 := by decide +kernel

private theorem ok_root_1_6_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix11237 = some suffix11238 := by decide +kernel

private theorem ok_root_1_6_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix11238 = some suffix11239 := by decide +kernel

private theorem ok_root_1_6_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix11239 = some suffix11240 := by decide +kernel

private theorem ok_root_1_6_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix11240 = some suffix11273 := by decide +kernel

private theorem ok_root_1_6_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix11273 = some suffix11304 := by decide +kernel

private theorem ok_root_1_6_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix11304 = some suffix11337 := by decide +kernel

private theorem ok_root_1_6_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix11337 = some suffix11368 := by decide +kernel

private theorem ok_root_1_6_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix11368 = some suffix11369 := by decide +kernel

private theorem ok_root_1_6_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix11369 = some suffix11370 := by decide +kernel

private theorem ok_root_1_6_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix11370 = some suffix11371 := by decide +kernel

private theorem ok_root_1_6_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix11371 = some suffix11372 := by decide +kernel

private theorem ok_root_1_6_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix11372 = some suffix11404 := by decide +kernel

private theorem ok_root_1_6_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix11404 = some suffix11436 := by decide +kernel

private theorem ok_root_1_6_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix11436 = some suffix11467 := by decide +kernel

private theorem ok_root_1_6_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix11467 = some suffix11500 := by decide +kernel

private theorem ok_root_1_6_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.l suffix11500 = some suffix11501 := by decide +kernel

private theorem ok_root_1_6_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.l.l T4_6.l.l T5_5.l.r suffix11501 = some suffix11501 := by decide +kernel

private theorem ok_root_1_6_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.l suffix11501 = some suffix11501 := by decide +kernel

private theorem ok_root_1_6_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.l.l T4_6.l.r T5_5.l.r suffix11501 = some suffix11501 := by decide +kernel

private theorem ok_root_1_6_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.l suffix11501 = some suffix11521 := by decide +kernel

private theorem ok_root_1_6_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.l.r T4_6.l.l T5_5.l.r suffix11521 = some suffix11532 := by decide +kernel

private theorem ok_root_1_6_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.l suffix11532 = some suffix11545 := by decide +kernel

private theorem ok_root_1_6_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.l.r T4_6.l.r T5_5.l.r suffix11545 = some suffix11555 := by decide +kernel

private theorem ok_root_1_6_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.l suffix11555 = some suffix11555 := by decide +kernel

private theorem ok_root_1_6_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.l.l T4_6.l.l T5_5.l.r suffix11555 = some suffix11555 := by decide +kernel

private theorem ok_root_1_6_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.l suffix11555 = some suffix11555 := by decide +kernel

private theorem ok_root_1_6_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.l.l T4_6.l.r T5_5.l.r suffix11555 = some suffix11555 := by decide +kernel

private theorem ok_root_1_6_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.l suffix11555 = some suffix11565 := by decide +kernel

private theorem ok_root_1_6_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.l.r T4_6.l.l T5_5.l.r suffix11565 = some suffix11576 := by decide +kernel

private theorem ok_root_1_6_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.l suffix11576 = some suffix11585 := by decide +kernel

private theorem ok_root_1_6_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.l.r T4_6.l.r T5_5.l.r suffix11585 = some suffix11600 := by decide +kernel

private theorem ok_root_1_6_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_6.l T5_5.l suffix11235 = some suffix11600 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_0.r T3_1.l T4_6.l T5_5.l suffix11236 = some suffix11600
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11237)
            · exact ok_root_1_6_5_b24_b0
            · exact ok_root_1_6_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11239)
            · exact ok_root_1_6_5_b24_b2
            · exact ok_root_1_6_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
            · exact ok_root_1_6_5_b24_b4
            · exact ok_root_1_6_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11337)
            · exact ok_root_1_6_5_b24_b6
            · exact ok_root_1_6_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11372)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11369)
            · exact ok_root_1_6_5_b24_b8
            · exact ok_root_1_6_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
            · exact ok_root_1_6_5_b24_b10
            · exact ok_root_1_6_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11404)
            · exact ok_root_1_6_5_b24_b12
            · exact ok_root_1_6_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11467)
            · exact ok_root_1_6_5_b24_b14
            · exact ok_root_1_6_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
            · exact ok_root_1_6_5_b24_b16
            · exact ok_root_1_6_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
            · exact ok_root_1_6_5_b24_b18
            · exact ok_root_1_6_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11521)
            · exact ok_root_1_6_5_b24_b20
            · exact ok_root_1_6_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11545)
            · exact ok_root_1_6_5_b24_b22
            · exact ok_root_1_6_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11555)
            · exact ok_root_1_6_5_b24_b24
            · exact ok_root_1_6_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11555)
            · exact ok_root_1_6_5_b24_b26
            · exact ok_root_1_6_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11565)
            · exact ok_root_1_6_5_b24_b28
            · exact ok_root_1_6_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11585)
            · exact ok_root_1_6_5_b24_b30
            · exact ok_root_1_6_5_b24_b31

private theorem ok_root_1_6_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_6.l T5_5.r suffix11600 = some suffix11609 := by decide +kernel

private theorem ok_root_1_6_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.l T4_6.r T5_5.l suffix11609 = some suffix11730 := by decide +kernel

private theorem ok_root_1_6_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.l T4_6.r T5_5.r suffix11730 = some suffix11735 := by decide +kernel

private theorem ok_root_1_6_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix11736 = some suffix11769 := by decide +kernel

private theorem ok_root_1_6_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix11769 = some suffix11802 := by decide +kernel

private theorem ok_root_1_6_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix11802 = some suffix11835 := by decide +kernel

private theorem ok_root_1_6_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix11835 = some suffix11868 := by decide +kernel

private theorem ok_root_1_6_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix11868 = some suffix11901 := by decide +kernel

private theorem ok_root_1_6_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix11901 = some suffix11934 := by decide +kernel

private theorem ok_root_1_6_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix11934 = some suffix11967 := by decide +kernel

private theorem ok_root_1_6_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix11967 = some suffix12000 := by decide +kernel

private theorem ok_root_1_6_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix12000 = some suffix12033 := by decide +kernel

private theorem ok_root_1_6_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix12033 = some suffix12066 := by decide +kernel

private theorem ok_root_1_6_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix12066 = some suffix12099 := by decide +kernel

private theorem ok_root_1_6_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix12099 = some suffix12132 := by decide +kernel

private theorem ok_root_1_6_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix12132 = some suffix12164 := by decide +kernel

private theorem ok_root_1_6_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix12164 = some suffix12197 := by decide +kernel

private theorem ok_root_1_6_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix12197 = some suffix12230 := by decide +kernel

private theorem ok_root_1_6_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix12230 = some suffix12263 := by decide +kernel

private theorem ok_root_1_6_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.l suffix12263 = some suffix12296 := by decide +kernel

private theorem ok_root_1_6_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.l T5_5.l.r suffix12296 = some suffix12326 := by decide +kernel

private theorem ok_root_1_6_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.l suffix12326 = some suffix12358 := by decide +kernel

private theorem ok_root_1_6_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.l.r T5_5.l.r suffix12358 = some suffix12388 := by decide +kernel

private theorem ok_root_1_6_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.l suffix12388 = some suffix12414 := by decide +kernel

private theorem ok_root_1_6_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.l T5_5.l.r suffix12414 = some suffix12415 := by decide +kernel

private theorem ok_root_1_6_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.l suffix12415 = some suffix12448 := by decide +kernel

private theorem ok_root_1_6_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.l.r T5_5.l.r suffix12448 = some suffix12479 := by decide +kernel

private theorem ok_root_1_6_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.l suffix12479 = some suffix12506 := by decide +kernel

private theorem ok_root_1_6_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.l T5_5.l.r suffix12506 = some suffix12539 := by decide +kernel

private theorem ok_root_1_6_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.l suffix12539 = some suffix12570 := by decide +kernel

private theorem ok_root_1_6_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.l.r T5_5.l.r suffix12570 = some suffix12603 := by decide +kernel

private theorem ok_root_1_6_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.l suffix12603 = some suffix12617 := by decide +kernel

private theorem ok_root_1_6_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.l T5_5.l.r suffix12617 = some suffix12643 := by decide +kernel

private theorem ok_root_1_6_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.l suffix12643 = some suffix12675 := by decide +kernel

private theorem ok_root_1_6_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.l.r T5_5.l.r suffix12675 = some suffix12708 := by decide +kernel

private theorem ok_root_1_6_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_6.l T5_5.l suffix11735 = some suffix12708 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_0.r T3_1.r T4_6.l T5_5.l suffix11736 = some suffix12708
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12263)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12000)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11769)
            · exact ok_root_1_6_5_b28_b0
            · exact ok_root_1_6_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11835)
            · exact ok_root_1_6_5_b28_b2
            · exact ok_root_1_6_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11901)
            · exact ok_root_1_6_5_b28_b4
            · exact ok_root_1_6_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11967)
            · exact ok_root_1_6_5_b28_b6
            · exact ok_root_1_6_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12033)
            · exact ok_root_1_6_5_b28_b8
            · exact ok_root_1_6_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12099)
            · exact ok_root_1_6_5_b28_b10
            · exact ok_root_1_6_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12164)
            · exact ok_root_1_6_5_b28_b12
            · exact ok_root_1_6_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12230)
            · exact ok_root_1_6_5_b28_b14
            · exact ok_root_1_6_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12479)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12296)
            · exact ok_root_1_6_5_b28_b16
            · exact ok_root_1_6_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12358)
            · exact ok_root_1_6_5_b28_b18
            · exact ok_root_1_6_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12414)
            · exact ok_root_1_6_5_b28_b20
            · exact ok_root_1_6_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12448)
            · exact ok_root_1_6_5_b28_b22
            · exact ok_root_1_6_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
            · exact ok_root_1_6_5_b28_b24
            · exact ok_root_1_6_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12570)
            · exact ok_root_1_6_5_b28_b26
            · exact ok_root_1_6_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12617)
            · exact ok_root_1_6_5_b28_b28
            · exact ok_root_1_6_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12675)
            · exact ok_root_1_6_5_b28_b30
            · exact ok_root_1_6_5_b28_b31

private theorem ok_root_1_6_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_6.l T5_5.r suffix12708 = some suffix12830 := by decide +kernel

private theorem ok_root_1_6_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.l suffix12831 = some suffix12864 := by decide +kernel

private theorem ok_root_1_6_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.r suffix12864 = some suffix12894 := by decide +kernel

private theorem ok_root_1_6_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.l suffix12894 = some suffix12912 := by decide +kernel

private theorem ok_root_1_6_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.r suffix12912 = some suffix12923 := by decide +kernel

private theorem ok_root_1_6_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.l suffix12923 = some suffix12956 := by decide +kernel

private theorem ok_root_1_6_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.r suffix12956 = some suffix12989 := by decide +kernel

private theorem ok_root_1_6_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.l suffix12989 = some suffix12990 := by decide +kernel

private theorem ok_root_1_6_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.r suffix12990 = some suffix12991 := by decide +kernel

private theorem ok_root_1_6_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.l suffix12991 = some suffix13024 := by decide +kernel

private theorem ok_root_1_6_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.r suffix13024 = some suffix13057 := by decide +kernel

private theorem ok_root_1_6_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.l suffix13057 = some suffix13083 := by decide +kernel

private theorem ok_root_1_6_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.r suffix13083 = some suffix13113 := by decide +kernel

private theorem ok_root_1_6_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.l suffix13113 = some suffix13146 := by decide +kernel

private theorem ok_root_1_6_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.r suffix13146 = some suffix13179 := by decide +kernel

private theorem ok_root_1_6_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.l suffix13179 = some suffix13180 := by decide +kernel

private theorem ok_root_1_6_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.l T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.r suffix13180 = some suffix13181 := by decide +kernel

private theorem ok_root_1_6_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.l suffix13181 = some suffix13200 := by decide +kernel

private theorem ok_root_1_6_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.r.l T5_5.l.r suffix13200 = some suffix13216 := by decide +kernel

private theorem ok_root_1_6_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.l suffix13216 = some suffix13217 := by decide +kernel

private theorem ok_root_1_6_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.l T4_6.r.r T5_5.l.r suffix13217 = some suffix13218 := by decide +kernel

private theorem ok_root_1_6_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.l suffix13218 = some suffix13219 := by decide +kernel

private theorem ok_root_1_6_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.r.l T5_5.l.r suffix13219 = some suffix13220 := by decide +kernel

private theorem ok_root_1_6_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.l suffix13220 = some suffix13221 := by decide +kernel

private theorem ok_root_1_6_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.l T3_1.r.r T4_6.r.r T5_5.l.r suffix13221 = some suffix13222 := by decide +kernel

private theorem ok_root_1_6_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.l suffix13222 = some suffix13243 := by decide +kernel

private theorem ok_root_1_6_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.r.l T5_5.l.r suffix13243 = some suffix13274 := by decide +kernel

private theorem ok_root_1_6_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.l suffix13274 = some suffix13275 := by decide +kernel

private theorem ok_root_1_6_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.l T4_6.r.r T5_5.l.r suffix13275 = some suffix13276 := by decide +kernel

private theorem ok_root_1_6_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.l suffix13276 = some suffix13305 := by decide +kernel

private theorem ok_root_1_6_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.r.l T5_5.l.r suffix13305 = some suffix13338 := by decide +kernel

private theorem ok_root_1_6_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.l suffix13338 = some suffix13339 := by decide +kernel

private theorem ok_root_1_6_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_0.r.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.r.r T2_0.r.r T3_1.r.r T4_6.r.r T5_5.l.r suffix13339 = some suffix13340 := by decide +kernel

private theorem ok_root_1_6_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_0.r T3_1.r T4_6.r T5_5.l suffix12830 = some suffix13340 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_0.r T3_1.r T4_6.r T5_5.l suffix12831 = some suffix13340
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13181)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12991)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12864)
            · exact ok_root_1_6_5_b30_b0
            · exact ok_root_1_6_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12912)
            · exact ok_root_1_6_5_b30_b2
            · exact ok_root_1_6_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12956)
            · exact ok_root_1_6_5_b30_b4
            · exact ok_root_1_6_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12990)
            · exact ok_root_1_6_5_b30_b6
            · exact ok_root_1_6_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13024)
            · exact ok_root_1_6_5_b30_b8
            · exact ok_root_1_6_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13083)
            · exact ok_root_1_6_5_b30_b10
            · exact ok_root_1_6_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13146)
            · exact ok_root_1_6_5_b30_b12
            · exact ok_root_1_6_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13180)
            · exact ok_root_1_6_5_b30_b14
            · exact ok_root_1_6_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13200)
            · exact ok_root_1_6_5_b30_b16
            · exact ok_root_1_6_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13217)
            · exact ok_root_1_6_5_b30_b18
            · exact ok_root_1_6_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13219)
            · exact ok_root_1_6_5_b30_b20
            · exact ok_root_1_6_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13221)
            · exact ok_root_1_6_5_b30_b22
            · exact ok_root_1_6_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13243)
            · exact ok_root_1_6_5_b30_b24
            · exact ok_root_1_6_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13275)
            · exact ok_root_1_6_5_b30_b26
            · exact ok_root_1_6_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13305)
            · exact ok_root_1_6_5_b30_b28
            · exact ok_root_1_6_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13339)
            · exact ok_root_1_6_5_b30_b30
            · exact ok_root_1_6_5_b30_b31

private theorem ok_root_1_6_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_0.r T3_1.r T4_6.r T5_5.r suffix13340 = some suffix13434 := by decide +kernel

private theorem ok_root_1_6_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_3 T2_0 T3_1 T4_6 T5_5 suffix7472 = some suffix13434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_0 T3_1 T4_6 T5_5 suffix7473 = some suffix13434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10930)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7630)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7982)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9010)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8633)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9956)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10828)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11009)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11013)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11199)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11234)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11600)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11730)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12708)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13340)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

private theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix13434 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix13436 = some suffix13436 := by decide +kernel

private theorem ok_root_1_6 : run_root_1 T4_6 suffix2750 = some suffix13436 := by
  have h12 : allH [] run_root_1_6 suffix13436 = some suffix13436 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

private theorem ok_root_1_7 : run_root_1 T4_7 suffix13436 = some suffix13498 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix13498 = some suffix13504 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix13504 = some suffix13508 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix13508 = some suffix13508 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix13508 = some suffix13508 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix49 = some suffix13508 := by
  have h12 : allH [] run_root_1 suffix13508 = some suffix13508 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_2.v).add v.v) T1_3 T2_0 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix13508 = some suffix13510 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix13510 = some suffix13512 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix13512 = some suffix13514 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix13514 = some suffix13514 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix13514 = some suffix13515 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix13515 = some suffix13551 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix13551 = some suffix13784 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix13784 = some suffix13794 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix13794 = some suffix13795 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix13795 = some suffix13795 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix13795 = some suffix13796 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix13796 = some suffix13798 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix13508 = some suffix13798 := by
  have h12 : allH [] run_root_2 suffix13798 = some suffix13798 := rfl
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

private theorem ok_root_3 : run_root T3_3 suffix13798 = some suffix13844 := by decide +kernel

private noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_4.v).add v.v) T1_3 T2_0 T3_4 v L5

private theorem ok_root_4_0 : run_root_4 T4_0 suffix13844 = some suffix13846 := by decide +kernel

private theorem ok_root_4_1 : run_root_4 T4_1 suffix13846 = some suffix13850 := by decide +kernel

private theorem ok_root_4_2 : run_root_4 T4_2 suffix13850 = some suffix13858 := by decide +kernel

private theorem ok_root_4_3 : run_root_4 T4_3 suffix13858 = some suffix13861 := by decide +kernel

private theorem ok_root_4_4 : run_root_4 T4_4 suffix13861 = some suffix13864 := by decide +kernel

private theorem ok_root_4_5 : run_root_4 T4_5 suffix13864 = some suffix14059 := by decide +kernel

private theorem ok_root_4_6 : run_root_4 T4_6 suffix14059 = some suffix14185 := by decide +kernel

private theorem ok_root_4_7 : run_root_4 T4_7 suffix14185 = some suffix14187 := by decide +kernel

private theorem ok_root_4_8 : run_root_4 T4_8 suffix14187 = some suffix14187 := by decide +kernel

private theorem ok_root_4_9 : run_root_4 T4_9 suffix14187 = some suffix14187 := by decide +kernel

private theorem ok_root_4_10 : run_root_4 T4_10 suffix14187 = some suffix14187 := by decide +kernel

private theorem ok_root_4_11 : run_root_4 T4_11 suffix14187 = some suffix14188 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix13844 = some suffix14188 := by
  have h12 : allH [] run_root_4 suffix14188 = some suffix14188 := rfl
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

private theorem ok_root_5 : run_root T3_5 suffix14188 = some suffix14231 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix14231 = some suffix14240 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix14240 = some suffix14247 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14247 = some suffix14266 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix14266 = some suffix14297 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14297 = some suffix14310 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix14310 = some suffix14320 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_0.v) T1_3 T2_0 L3 L4 L5 suffix0 = some suffix14320 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_3_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_3 T2_0 L3 L4 L5 hs_3_0 = true := by
  rw [Replay03_00.original]
  exact Replay03_00.checked
#print axioms sub2_3_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_3_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
