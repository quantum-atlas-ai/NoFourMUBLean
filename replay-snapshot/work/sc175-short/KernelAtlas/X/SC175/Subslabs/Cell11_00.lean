import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_0.v).add v.v) T1_11 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add v.v) T1_11 T2_0 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix14 = some suffix27 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_0 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix27 = some suffix33 := by decide +kernel

private theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.l suffix34 = some suffix45 := by decide +kernel

private theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.r suffix45 = some suffix86 := by decide +kernel

private theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.l suffix86 = some suffix91 := by decide +kernel

private theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.r suffix91 = some suffix160 := by decide +kernel

private theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.l suffix160 = some suffix266 := by decide +kernel

private theorem ok_root_2_7_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l suffix267 = some suffix268 := by decide +kernel

private theorem ok_root_2_7_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r suffix268 = some suffix269 := by decide +kernel

private theorem ok_root_2_7_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l suffix269 = some suffix302 := by decide +kernel

private theorem ok_root_2_7_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r suffix302 = some suffix333 := by decide +kernel

private theorem ok_root_2_7_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l suffix333 = some suffix334 := by decide +kernel

private theorem ok_root_2_7_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r suffix334 = some suffix335 := by decide +kernel

private theorem ok_root_2_7_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l suffix335 = some suffix368 := by decide +kernel

private theorem ok_root_2_7_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r suffix368 = some suffix401 := by decide +kernel

private theorem ok_root_2_7_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l suffix401 = some suffix402 := by decide +kernel

private theorem ok_root_2_7_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r suffix402 = some suffix402 := by decide +kernel

private theorem ok_root_2_7_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l suffix402 = some suffix403 := by decide +kernel

private theorem ok_root_2_7_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r suffix403 = some suffix404 := by decide +kernel

private theorem ok_root_2_7_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l suffix404 = some suffix405 := by decide +kernel

private theorem ok_root_2_7_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r suffix405 = some suffix406 := by decide +kernel

private theorem ok_root_2_7_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l suffix406 = some suffix426 := by decide +kernel

private theorem ok_root_2_7_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r suffix426 = some suffix445 := by decide +kernel

private theorem ok_root_2_7_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l suffix445 = some suffix446 := by decide +kernel

private theorem ok_root_2_7_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r suffix446 = some suffix447 := by decide +kernel

private theorem ok_root_2_7_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l suffix447 = some suffix477 := by decide +kernel

private theorem ok_root_2_7_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r suffix477 = some suffix499 := by decide +kernel

private theorem ok_root_2_7_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l suffix499 = some suffix500 := by decide +kernel

private theorem ok_root_2_7_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r suffix500 = some suffix501 := by decide +kernel

private theorem ok_root_2_7_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l suffix501 = some suffix528 := by decide +kernel

private theorem ok_root_2_7_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r suffix528 = some suffix551 := by decide +kernel

private theorem ok_root_2_7_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l suffix551 = some suffix552 := by decide +kernel

private theorem ok_root_2_7_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r suffix552 = some suffix552 := by decide +kernel

private theorem ok_root_2_7_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l suffix552 = some suffix553 := by decide +kernel

private theorem ok_root_2_7_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r suffix553 = some suffix554 := by decide +kernel

private theorem ok_root_2_7_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l suffix554 = some suffix555 := by decide +kernel

private theorem ok_root_2_7_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r suffix555 = some suffix555 := by decide +kernel

private theorem ok_root_2_7_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l suffix555 = some suffix574 := by decide +kernel

private theorem ok_root_2_7_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r suffix574 = some suffix588 := by decide +kernel

private theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.r suffix266 = some suffix588 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.r suffix267 = some suffix588
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix268)
            · exact ok_root_2_7_2_b5_b0
            · exact ok_root_2_7_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
            · exact ok_root_2_7_2_b5_b2
            · exact ok_root_2_7_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_2_7_2_b5_b4
            · exact ok_root_2_7_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_2_7_2_b5_b6
            · exact ok_root_2_7_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_2_7_2_b5_b8
            · exact ok_root_2_7_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_2_7_2_b5_b10
            · exact ok_root_2_7_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
            · exact ok_root_2_7_2_b5_b12
            · exact ok_root_2_7_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
            · exact ok_root_2_7_2_b5_b14
            · exact ok_root_2_7_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_7_2_b5_b16
            · exact ok_root_2_7_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_2_7_2_b5_b18
            · exact ok_root_2_7_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_2_7_2_b5_b20
            · exact ok_root_2_7_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_2_7_2_b5_b22
            · exact ok_root_2_7_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
            · exact ok_root_2_7_2_b5_b24
            · exact ok_root_2_7_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_2_7_2_b5_b26
            · exact ok_root_2_7_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_2_7_2_b5_b28
            · exact ok_root_2_7_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_7_2_b5_b30
            · exact ok_root_2_7_2_b5_b31

private theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_2.l suffix588 = some suffix797 := by decide +kernel

private theorem ok_root_2_7_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix798 = some suffix831 := by decide +kernel

private theorem ok_root_2_7_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix831 = some suffix864 := by decide +kernel

private theorem ok_root_2_7_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix864 = some suffix895 := by decide +kernel

private theorem ok_root_2_7_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix895 = some suffix928 := by decide +kernel

private theorem ok_root_2_7_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix928 = some suffix961 := by decide +kernel

private theorem ok_root_2_7_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix961 = some suffix994 := by decide +kernel

private theorem ok_root_2_7_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix994 = some suffix1027 := by decide +kernel

private theorem ok_root_2_7_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1027 = some suffix1060 := by decide +kernel

private theorem ok_root_2_7_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1060 = some suffix1083 := by decide +kernel

private theorem ok_root_2_7_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix1083 = some suffix1084 := by decide +kernel

private theorem ok_root_2_7_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix1084 = some suffix1085 := by decide +kernel

private theorem ok_root_2_7_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix1085 = some suffix1086 := by decide +kernel

private theorem ok_root_2_7_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix1086 = some suffix1119 := by decide +kernel

private theorem ok_root_2_7_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix1119 = some suffix1152 := by decide +kernel

private theorem ok_root_2_7_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix1152 = some suffix1185 := by decide +kernel

private theorem ok_root_2_7_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix1185 = some suffix1218 := by decide +kernel

private theorem ok_root_2_7_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix1218 = some suffix1249 := by decide +kernel

private theorem ok_root_2_7_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix1249 = some suffix1282 := by decide +kernel

private theorem ok_root_2_7_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix1282 = some suffix1303 := by decide +kernel

private theorem ok_root_2_7_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix1303 = some suffix1336 := by decide +kernel

private theorem ok_root_2_7_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix1336 = some suffix1369 := by decide +kernel

private theorem ok_root_2_7_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix1369 = some suffix1402 := by decide +kernel

private theorem ok_root_2_7_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix1402 = some suffix1435 := by decide +kernel

private theorem ok_root_2_7_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1435 = some suffix1468 := by decide +kernel

private theorem ok_root_2_7_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1468 = some suffix1489 := by decide +kernel

private theorem ok_root_2_7_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix1489 = some suffix1490 := by decide +kernel

private theorem ok_root_2_7_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix1490 = some suffix1491 := by decide +kernel

private theorem ok_root_2_7_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix1491 = some suffix1492 := by decide +kernel

private theorem ok_root_2_7_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix1492 = some suffix1525 := by decide +kernel

private theorem ok_root_2_7_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix1525 = some suffix1558 := by decide +kernel

private theorem ok_root_2_7_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix1558 = some suffix1590 := by decide +kernel

private theorem ok_root_2_7_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix1590 = some suffix1623 := by decide +kernel

private theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_2.r suffix797 = some suffix1623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_7.r T5_2.r suffix798 = some suffix1623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1218)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix831)
            · exact ok_root_2_7_2_b7_b0
            · exact ok_root_2_7_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_2_7_2_b7_b2
            · exact ok_root_2_7_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_2_7_2_b7_b4
            · exact ok_root_2_7_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1027)
            · exact ok_root_2_7_2_b7_b6
            · exact ok_root_2_7_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_2_7_2_b7_b8
            · exact ok_root_2_7_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_2_7_2_b7_b10
            · exact ok_root_2_7_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1119)
            · exact ok_root_2_7_2_b7_b12
            · exact ok_root_2_7_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1185)
            · exact ok_root_2_7_2_b7_b14
            · exact ok_root_2_7_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1249)
            · exact ok_root_2_7_2_b7_b16
            · exact ok_root_2_7_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
            · exact ok_root_2_7_2_b7_b18
            · exact ok_root_2_7_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_2_7_2_b7_b20
            · exact ok_root_2_7_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1435)
            · exact ok_root_2_7_2_b7_b22
            · exact ok_root_2_7_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
            · exact ok_root_2_7_2_b7_b24
            · exact ok_root_2_7_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
            · exact ok_root_2_7_2_b7_b26
            · exact ok_root_2_7_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1525)
            · exact ok_root_2_7_2_b7_b28
            · exact ok_root_2_7_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
            · exact ok_root_2_7_2_b7_b30
            · exact ok_root_2_7_2_b7_b31

private theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.l T4_7.l T5_2.l suffix1623 = some suffix1624 := by decide +kernel

private theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.l T4_7.l T5_2.r suffix1624 = some suffix1625 := by decide +kernel

private theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.l T4_7.r T5_2.l suffix1625 = some suffix1625 := by decide +kernel

private theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.l T4_7.r T5_2.r suffix1625 = some suffix1626 := by decide +kernel

private theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_7.l T5_2.l suffix1626 = some suffix1627 := by decide +kernel

private theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_7.l T5_2.r suffix1627 = some suffix1633 := by decide +kernel

private theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_7.r T5_2.l suffix1633 = some suffix1638 := by decide +kernel

private theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_7.r T5_2.r suffix1638 = some suffix1656 := by decide +kernel

private theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_7.l T5_2.l suffix1656 = some suffix1657 := by decide +kernel

private theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_7.l T5_2.r suffix1657 = some suffix1658 := by decide +kernel

private theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_7.r T5_2.l suffix1658 = some suffix1659 := by decide +kernel

private theorem ok_root_2_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_7.r T5_2.r suffix1659 = some suffix1660 := by decide +kernel

private theorem ok_root_2_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_7.l T5_2.l suffix1660 = some suffix1661 := by decide +kernel

private theorem ok_root_2_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_7.l T5_2.r suffix1661 = some suffix1670 := by decide +kernel

private theorem ok_root_2_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_7.r T5_2.l suffix1670 = some suffix1677 := by decide +kernel

private theorem ok_root_2_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_7.r T5_2.r suffix1677 = some suffix1699 := by decide +kernel

private theorem ok_root_2_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_7.l T5_2.l suffix1699 = some suffix1700 := by decide +kernel

private theorem ok_root_2_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_7.l T5_2.r suffix1700 = some suffix1701 := by decide +kernel

private theorem ok_root_2_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_7.r T5_2.l suffix1701 = some suffix1701 := by decide +kernel

private theorem ok_root_2_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_7.r T5_2.r suffix1701 = some suffix1702 := by decide +kernel

private theorem ok_root_2_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_7.l T5_2.l suffix1702 = some suffix1703 := by decide +kernel

private theorem ok_root_2_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_7.l T5_2.r suffix1703 = some suffix1704 := by decide +kernel

private theorem ok_root_2_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_7.r T5_2.l suffix1704 = some suffix1706 := by decide +kernel

private theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_7.r T5_2.r suffix1706 = some suffix1717 := by decide +kernel

private theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_11 T2_0 T3_2 T4_7 T5_2 suffix33 = some suffix1717 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_2 T4_7 T5_2 suffix34 = some suffix1717
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix86)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix45)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix91)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1638)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1703)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

private theorem ok_root_2_7_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_3.l suffix1718 = some suffix1721 := by decide +kernel

private theorem ok_root_2_7_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_3.r suffix1721 = some suffix1721 := by decide +kernel

private theorem ok_root_2_7_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_3.l suffix1721 = some suffix1732 := by decide +kernel

private theorem ok_root_2_7_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_3.r suffix1732 = some suffix1733 := by decide +kernel

private theorem ok_root_2_7_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_3.l suffix1733 = some suffix1743 := by decide +kernel

private theorem ok_root_2_7_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_3.r suffix1743 = some suffix1743 := by decide +kernel

private theorem ok_root_2_7_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_3.l.l suffix1744 = some suffix1776 := by decide +kernel

private theorem ok_root_2_7_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_3.l.r suffix1776 = some suffix1777 := by decide +kernel

private theorem ok_root_2_7_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_3.l.l suffix1777 = some suffix1810 := by decide +kernel

private theorem ok_root_2_7_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_3.l.r suffix1810 = some suffix1811 := by decide +kernel

private theorem ok_root_2_7_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_3.l.l suffix1811 = some suffix1844 := by decide +kernel

private theorem ok_root_2_7_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_3.l.r suffix1844 = some suffix1845 := by decide +kernel

private theorem ok_root_2_7_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_3.l.l suffix1845 = some suffix1878 := by decide +kernel

private theorem ok_root_2_7_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_3.l.r suffix1878 = some suffix1879 := by decide +kernel

private theorem ok_root_2_7_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_3.l.l suffix1879 = some suffix1880 := by decide +kernel

private theorem ok_root_2_7_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_3.l.r suffix1880 = some suffix1881 := by decide +kernel

private theorem ok_root_2_7_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_3.l.l suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_2_7_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_3.l.r suffix1882 = some suffix1883 := by decide +kernel

private theorem ok_root_2_7_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_3.l.l suffix1883 = some suffix1912 := by decide +kernel

private theorem ok_root_2_7_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_3.l.r suffix1912 = some suffix1913 := by decide +kernel

private theorem ok_root_2_7_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_3.l.l suffix1913 = some suffix1946 := by decide +kernel

private theorem ok_root_2_7_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_3.l.r suffix1946 = some suffix1947 := by decide +kernel

private theorem ok_root_2_7_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_3.l.l suffix1947 = some suffix1948 := by decide +kernel

private theorem ok_root_2_7_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_3.l.r suffix1948 = some suffix1949 := by decide +kernel

private theorem ok_root_2_7_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_3.l.l suffix1949 = some suffix1950 := by decide +kernel

private theorem ok_root_2_7_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_3.l.r suffix1950 = some suffix1951 := by decide +kernel

private theorem ok_root_2_7_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_3.l.l suffix1951 = some suffix1983 := by decide +kernel

private theorem ok_root_2_7_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_3.l.r suffix1983 = some suffix1984 := by decide +kernel

private theorem ok_root_2_7_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_3.l.l suffix1984 = some suffix2017 := by decide +kernel

private theorem ok_root_2_7_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_3.l.r suffix2017 = some suffix2018 := by decide +kernel

private theorem ok_root_2_7_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_3.l.l suffix2018 = some suffix2019 := by decide +kernel

private theorem ok_root_2_7_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_3.l.r suffix2019 = some suffix2020 := by decide +kernel

private theorem ok_root_2_7_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.r T5_3.l.l suffix2020 = some suffix2021 := by decide +kernel

private theorem ok_root_2_7_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.r T5_3.l.r suffix2021 = some suffix2022 := by decide +kernel

private theorem ok_root_2_7_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.l T5_3.l.l suffix2022 = some suffix2047 := by decide +kernel

private theorem ok_root_2_7_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.l T5_3.l.r suffix2047 = some suffix2048 := by decide +kernel

private theorem ok_root_2_7_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.r T5_3.l.l suffix2048 = some suffix2081 := by decide +kernel

private theorem ok_root_2_7_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.r.r T5_3.l.r suffix2081 = some suffix2082 := by decide +kernel

private theorem ok_root_2_7_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_3.l suffix1743 = some suffix2082 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_7.r T5_3.l suffix1744 = some suffix2082
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1947)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1879)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
            · exact ok_root_2_7_3_b6_b0
            · exact ok_root_2_7_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1810)
            · exact ok_root_2_7_3_b6_b2
            · exact ok_root_2_7_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1844)
            · exact ok_root_2_7_3_b6_b4
            · exact ok_root_2_7_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
            · exact ok_root_2_7_3_b6_b6
            · exact ok_root_2_7_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1883)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_2_7_3_b6_b8
            · exact ok_root_2_7_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_2_7_3_b6_b10
            · exact ok_root_2_7_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1912)
            · exact ok_root_2_7_3_b6_b12
            · exact ok_root_2_7_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1946)
            · exact ok_root_2_7_3_b6_b14
            · exact ok_root_2_7_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2018)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1948)
            · exact ok_root_2_7_3_b6_b16
            · exact ok_root_2_7_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1950)
            · exact ok_root_2_7_3_b6_b18
            · exact ok_root_2_7_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1983)
            · exact ok_root_2_7_3_b6_b20
            · exact ok_root_2_7_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2017)
            · exact ok_root_2_7_3_b6_b22
            · exact ok_root_2_7_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2019)
            · exact ok_root_2_7_3_b6_b24
            · exact ok_root_2_7_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
            · exact ok_root_2_7_3_b6_b26
            · exact ok_root_2_7_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2047)
            · exact ok_root_2_7_3_b6_b28
            · exact ok_root_2_7_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
            · exact ok_root_2_7_3_b6_b30
            · exact ok_root_2_7_3_b6_b31

private theorem ok_root_2_7_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_3.r suffix2082 = some suffix2083 := by decide +kernel

private theorem ok_root_2_7_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_7.l T5_3.l suffix2083 = some suffix2083 := by decide +kernel

private theorem ok_root_2_7_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_7.l T5_3.r suffix2083 = some suffix2083 := by decide +kernel

private theorem ok_root_2_7_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_7.r T5_3.l suffix2083 = some suffix2084 := by decide +kernel

private theorem ok_root_2_7_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_7.r T5_3.r suffix2084 = some suffix2084 := by decide +kernel

private theorem ok_root_2_7_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_7.l T5_3.l suffix2084 = some suffix2085 := by decide +kernel

private theorem ok_root_2_7_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_7.l T5_3.r suffix2085 = some suffix2085 := by decide +kernel

private theorem ok_root_2_7_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_7.r T5_3.l suffix2085 = some suffix2095 := by decide +kernel

private theorem ok_root_2_7_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_7.r T5_3.r suffix2095 = some suffix2095 := by decide +kernel

private theorem ok_root_2_7_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_7.l T5_3.l suffix2095 = some suffix2096 := by decide +kernel

private theorem ok_root_2_7_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_7.l T5_3.r suffix2096 = some suffix2096 := by decide +kernel

private theorem ok_root_2_7_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_7.r T5_3.l suffix2096 = some suffix2097 := by decide +kernel

private theorem ok_root_2_7_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_7.r T5_3.r suffix2097 = some suffix2097 := by decide +kernel

private theorem ok_root_2_7_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_7.l T5_3.l suffix2097 = some suffix2098 := by decide +kernel

private theorem ok_root_2_7_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_7.l T5_3.r suffix2098 = some suffix2098 := by decide +kernel

private theorem ok_root_2_7_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_7.r T5_3.l suffix2098 = some suffix2113 := by decide +kernel

private theorem ok_root_2_7_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_7.r T5_3.r suffix2113 = some suffix2114 := by decide +kernel

private theorem ok_root_2_7_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.l T4_7.l T5_3.l suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_7_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.l T4_7.l T5_3.r suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_7_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.l T4_7.r T5_3.l suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_7_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.l T4_7.r T5_3.r suffix2114 = some suffix2114 := by decide +kernel

private theorem ok_root_2_7_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.r T4_7.l T5_3.l suffix2114 = some suffix2115 := by decide +kernel

private theorem ok_root_2_7_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.r T4_7.l T5_3.r suffix2115 = some suffix2115 := by decide +kernel

private theorem ok_root_2_7_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.r T4_7.r T5_3.l suffix2115 = some suffix2116 := by decide +kernel

private theorem ok_root_2_7_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.r T4_7.r T5_3.r suffix2116 = some suffix2116 := by decide +kernel

private theorem ok_root_2_7_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_7.v).add T5_3.v) T1_11 T2_0 T3_2 T4_7 T5_3 suffix1717 = some suffix2116 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_2 T4_7 T5_3 suffix1718 = some suffix2116
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2095)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_2_7_3_b0
            · exact ok_root_2_7_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
            · exact ok_root_2_7_3_b2
            · exact ok_root_2_7_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
            · exact ok_root_2_7_3_b4
            · exact ok_root_2_7_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
            · exact ok_root_2_7_3_b6
            · exact ok_root_2_7_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_2_7_3_b8
            · exact ok_root_2_7_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2084)
            · exact ok_root_2_7_3_b10
            · exact ok_root_2_7_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
            · exact ok_root_2_7_3_b12
            · exact ok_root_2_7_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2095)
            · exact ok_root_2_7_3_b14
            · exact ok_root_2_7_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
            · exact ok_root_2_7_3_b16
            · exact ok_root_2_7_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_2_7_3_b18
            · exact ok_root_2_7_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2098)
            · exact ok_root_2_7_3_b20
            · exact ok_root_2_7_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
            · exact ok_root_2_7_3_b22
            · exact ok_root_2_7_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_7_3_b24
            · exact ok_root_2_7_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_2_7_3_b26
            · exact ok_root_2_7_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
            · exact ok_root_2_7_3_b28
            · exact ok_root_2_7_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
            · exact ok_root_2_7_3_b30
            · exact ok_root_2_7_3_b31

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix2116 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_10 : run_root_2_7 T5_10 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix27 = some suffix2117 := by
  have h12 : allH [] run_root_2_7 suffix2117 = some suffix2117 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

private noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_8.v).add v.v) T1_11 T2_0 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix2117 = some suffix2117 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix2117 = some suffix2118 := by decide +kernel

private theorem ok_root_2_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_2.l suffix2119 = some suffix2119 := by decide +kernel

private theorem ok_root_2_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_2.r suffix2119 = some suffix2123 := by decide +kernel

private theorem ok_root_2_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_2.l suffix2123 = some suffix2123 := by decide +kernel

private theorem ok_root_2_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_2.r suffix2123 = some suffix2123 := by decide +kernel

private theorem ok_root_2_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_2.l suffix2123 = some suffix2129 := by decide +kernel

private theorem ok_root_2_8_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_2.r.l suffix2130 = some suffix2131 := by decide +kernel

private theorem ok_root_2_8_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_2.r.r suffix2131 = some suffix2162 := by decide +kernel

private theorem ok_root_2_8_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_2.r.l suffix2162 = some suffix2162 := by decide +kernel

private theorem ok_root_2_8_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_2.r.r suffix2162 = some suffix2163 := by decide +kernel

private theorem ok_root_2_8_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_2.r.l suffix2163 = some suffix2196 := by decide +kernel

private theorem ok_root_2_8_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_2.r.r suffix2196 = some suffix2229 := by decide +kernel

private theorem ok_root_2_8_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_2.r.l suffix2229 = some suffix2230 := by decide +kernel

private theorem ok_root_2_8_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_2.r.r suffix2230 = some suffix2231 := by decide +kernel

private theorem ok_root_2_8_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_2.r.l suffix2231 = some suffix2232 := by decide +kernel

private theorem ok_root_2_8_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_2.r.r suffix2232 = some suffix2233 := by decide +kernel

private theorem ok_root_2_8_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_2.r.l suffix2233 = some suffix2233 := by decide +kernel

private theorem ok_root_2_8_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_2.r.r suffix2233 = some suffix2234 := by decide +kernel

private theorem ok_root_2_8_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_2.r.l suffix2234 = some suffix2235 := by decide +kernel

private theorem ok_root_2_8_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_2.r.r suffix2235 = some suffix2268 := by decide +kernel

private theorem ok_root_2_8_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_2.r.l suffix2268 = some suffix2269 := by decide +kernel

private theorem ok_root_2_8_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_2.r.r suffix2269 = some suffix2270 := by decide +kernel

private theorem ok_root_2_8_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_2.r.l suffix2270 = some suffix2271 := by decide +kernel

private theorem ok_root_2_8_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_2.r.r suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_2_8_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_2.r.l suffix2272 = some suffix2272 := by decide +kernel

private theorem ok_root_2_8_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_2.r.r suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_2_8_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_2.r.l suffix2273 = some suffix2296 := by decide +kernel

private theorem ok_root_2_8_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_2.r.r suffix2296 = some suffix2329 := by decide +kernel

private theorem ok_root_2_8_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_2.r.l suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_2_8_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_2.r.r suffix2330 = some suffix2331 := by decide +kernel

private theorem ok_root_2_8_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_2.r.l suffix2331 = some suffix2332 := by decide +kernel

private theorem ok_root_2_8_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_2.r.r suffix2332 = some suffix2333 := by decide +kernel

private theorem ok_root_2_8_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_2.r.l suffix2333 = some suffix2333 := by decide +kernel

private theorem ok_root_2_8_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_2.r.r suffix2333 = some suffix2334 := by decide +kernel

private theorem ok_root_2_8_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_2.r.l suffix2334 = some suffix2354 := by decide +kernel

private theorem ok_root_2_8_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_2.r.r suffix2354 = some suffix2387 := by decide +kernel

private theorem ok_root_2_8_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_2.r.l suffix2387 = some suffix2388 := by decide +kernel

private theorem ok_root_2_8_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_2.r.r suffix2388 = some suffix2389 := by decide +kernel

private theorem ok_root_2_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_2.r suffix2129 = some suffix2389 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_8.l T5_2.r suffix2130 = some suffix2389
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2131)
            · exact ok_root_2_8_2_b5_b0
            · exact ok_root_2_8_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
            · exact ok_root_2_8_2_b5_b2
            · exact ok_root_2_8_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2196)
            · exact ok_root_2_8_2_b5_b4
            · exact ok_root_2_8_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2230)
            · exact ok_root_2_8_2_b5_b6
            · exact ok_root_2_8_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2232)
            · exact ok_root_2_8_2_b5_b8
            · exact ok_root_2_8_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
            · exact ok_root_2_8_2_b5_b10
            · exact ok_root_2_8_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_2_8_2_b5_b12
            · exact ok_root_2_8_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_2_8_2_b5_b14
            · exact ok_root_2_8_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_8_2_b5_b16
            · exact ok_root_2_8_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_2_8_2_b5_b18
            · exact ok_root_2_8_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2296)
            · exact ok_root_2_8_2_b5_b20
            · exact ok_root_2_8_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_2_8_2_b5_b22
            · exact ok_root_2_8_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2334)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2332)
            · exact ok_root_2_8_2_b5_b24
            · exact ok_root_2_8_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2333)
            · exact ok_root_2_8_2_b5_b26
            · exact ok_root_2_8_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_2_8_2_b5_b28
            · exact ok_root_2_8_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2388)
            · exact ok_root_2_8_2_b5_b30
            · exact ok_root_2_8_2_b5_b31

private theorem ok_root_2_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_2.l suffix2389 = some suffix2389 := by decide +kernel

private theorem ok_root_2_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_2.r suffix2389 = some suffix2392 := by decide +kernel

private theorem ok_root_2_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_2.l suffix2392 = some suffix2392 := by decide +kernel

private theorem ok_root_2_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_2.r suffix2392 = some suffix2392 := by decide +kernel

private theorem ok_root_2_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_2.l suffix2392 = some suffix2392 := by decide +kernel

private theorem ok_root_2_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_2.r suffix2392 = some suffix2392 := by decide +kernel

private theorem ok_root_2_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_2.l suffix2392 = some suffix2393 := by decide +kernel

private theorem ok_root_2_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_2.r suffix2393 = some suffix2402 := by decide +kernel

private theorem ok_root_2_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.l suffix2402 = some suffix2402 := by decide +kernel

private theorem ok_root_2_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_2.r suffix2402 = some suffix2402 := by decide +kernel

private theorem ok_root_2_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.l suffix2402 = some suffix2402 := by decide +kernel

private theorem ok_root_2_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_2.r suffix2402 = some suffix2403 := by decide +kernel

private theorem ok_root_2_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.l suffix2403 = some suffix2403 := by decide +kernel

private theorem ok_root_2_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_2.r suffix2403 = some suffix2403 := by decide +kernel

private theorem ok_root_2_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.l suffix2403 = some suffix2404 := by decide +kernel

private theorem ok_root_2_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_2.r suffix2404 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.l suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_2.r suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.l suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_2.r suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.l suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_2.r suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.l suffix2414 = some suffix2414 := by decide +kernel

private theorem ok_root_2_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_2.r suffix2414 = some suffix2419 := by decide +kernel

private theorem ok_root_2_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.l suffix2419 = some suffix2419 := by decide +kernel

private theorem ok_root_2_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_2.r suffix2419 = some suffix2419 := by decide +kernel

private theorem ok_root_2_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_8.v).add T5_2.v) T1_11 T2_0 T3_2 T4_8 T5_2 suffix2118 = some suffix2419 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_2 T4_8 T5_2 suffix2119 = some suffix2419
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_2_8_2_b0
            · exact ok_root_2_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2123)
            · exact ok_root_2_8_2_b2
            · exact ok_root_2_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2129)
            · exact ok_root_2_8_2_b4
            · exact ok_root_2_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2389)
            · exact ok_root_2_8_2_b6
            · exact ok_root_2_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_2_8_2_b8
            · exact ok_root_2_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_2_8_2_b10
            · exact ok_root_2_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
            · exact ok_root_2_8_2_b12
            · exact ok_root_2_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_8_2_b14
            · exact ok_root_2_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_2_8_2_b16
            · exact ok_root_2_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
            · exact ok_root_2_8_2_b18
            · exact ok_root_2_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
            · exact ok_root_2_8_2_b20
            · exact ok_root_2_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b22
            · exact ok_root_2_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b24
            · exact ok_root_2_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b26
            · exact ok_root_2_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_2_8_2_b28
            · exact ok_root_2_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2419)
            · exact ok_root_2_8_2_b30
            · exact ok_root_2_8_2_b31

private theorem ok_root_2_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.l suffix2420 = some suffix2425 := by decide +kernel

private theorem ok_root_2_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.l T5_3.r suffix2425 = some suffix2426 := by decide +kernel

private theorem ok_root_2_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.l suffix2426 = some suffix2426 := by decide +kernel

private theorem ok_root_2_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.l T4_8.r T5_3.r suffix2426 = some suffix2426 := by decide +kernel

private theorem ok_root_2_8_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2427 = some suffix2460 := by decide +kernel

private theorem ok_root_2_8_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2460 = some suffix2461 := by decide +kernel

private theorem ok_root_2_8_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2461 = some suffix2462 := by decide +kernel

private theorem ok_root_2_8_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2462 = some suffix2463 := by decide +kernel

private theorem ok_root_2_8_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2463 = some suffix2496 := by decide +kernel

private theorem ok_root_2_8_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2496 = some suffix2529 := by decide +kernel

private theorem ok_root_2_8_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2529 = some suffix2562 := by decide +kernel

private theorem ok_root_2_8_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2562 = some suffix2563 := by decide +kernel

private theorem ok_root_2_8_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix2563 = some suffix2564 := by decide +kernel

private theorem ok_root_2_8_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix2564 = some suffix2565 := by decide +kernel

private theorem ok_root_2_8_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix2565 = some suffix2566 := by decide +kernel

private theorem ok_root_2_8_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix2566 = some suffix2567 := by decide +kernel

private theorem ok_root_2_8_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix2567 = some suffix2600 := by decide +kernel

private theorem ok_root_2_8_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix2600 = some suffix2601 := by decide +kernel

private theorem ok_root_2_8_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix2601 = some suffix2602 := by decide +kernel

private theorem ok_root_2_8_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix2602 = some suffix2603 := by decide +kernel

private theorem ok_root_2_8_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.l suffix2603 = some suffix2604 := by decide +kernel

private theorem ok_root_2_8_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.l T5_3.l.r suffix2604 = some suffix2605 := by decide +kernel

private theorem ok_root_2_8_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.l suffix2605 = some suffix2606 := by decide +kernel

private theorem ok_root_2_8_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_8.l.r T5_3.l.r suffix2606 = some suffix2607 := by decide +kernel

private theorem ok_root_2_8_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.l suffix2607 = some suffix2640 := by decide +kernel

private theorem ok_root_2_8_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.l T5_3.l.r suffix2640 = some suffix2641 := by decide +kernel

private theorem ok_root_2_8_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.l suffix2641 = some suffix2642 := by decide +kernel

private theorem ok_root_2_8_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_8.l.r T5_3.l.r suffix2642 = some suffix2643 := by decide +kernel

private theorem ok_root_2_8_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.l suffix2643 = some suffix2644 := by decide +kernel

private theorem ok_root_2_8_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.l T5_3.l.r suffix2644 = some suffix2645 := by decide +kernel

private theorem ok_root_2_8_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.l suffix2645 = some suffix2646 := by decide +kernel

private theorem ok_root_2_8_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_8.l.r T5_3.l.r suffix2646 = some suffix2647 := by decide +kernel

private theorem ok_root_2_8_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.l suffix2647 = some suffix2680 := by decide +kernel

private theorem ok_root_2_8_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.l T5_3.l.r suffix2680 = some suffix2681 := by decide +kernel

private theorem ok_root_2_8_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.l suffix2681 = some suffix2682 := by decide +kernel

private theorem ok_root_2_8_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_8.l.r T5_3.l.r suffix2682 = some suffix2683 := by decide +kernel

private theorem ok_root_2_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.l suffix2426 = some suffix2683 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.l suffix2427 = some suffix2683
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2603)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_8_3_b4_b0
            · exact ok_root_2_8_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2462)
            · exact ok_root_2_8_3_b4_b2
            · exact ok_root_2_8_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_8_3_b4_b4
            · exact ok_root_2_8_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2562)
            · exact ok_root_2_8_3_b4_b6
            · exact ok_root_2_8_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2564)
            · exact ok_root_2_8_3_b4_b8
            · exact ok_root_2_8_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_8_3_b4_b10
            · exact ok_root_2_8_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_2_8_3_b4_b12
            · exact ok_root_2_8_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2602)
            · exact ok_root_2_8_3_b4_b14
            · exact ok_root_2_8_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2604)
            · exact ok_root_2_8_3_b4_b16
            · exact ok_root_2_8_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2606)
            · exact ok_root_2_8_3_b4_b18
            · exact ok_root_2_8_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
            · exact ok_root_2_8_3_b4_b20
            · exact ok_root_2_8_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_2_8_3_b4_b22
            · exact ok_root_2_8_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2644)
            · exact ok_root_2_8_3_b4_b24
            · exact ok_root_2_8_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
            · exact ok_root_2_8_3_b4_b26
            · exact ok_root_2_8_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_2_8_3_b4_b28
            · exact ok_root_2_8_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2682)
            · exact ok_root_2_8_3_b4_b30
            · exact ok_root_2_8_3_b4_b31

private theorem ok_root_2_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.l T5_3.r suffix2683 = some suffix2697 := by decide +kernel

private theorem ok_root_2_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.l suffix2697 = some suffix2708 := by decide +kernel

private theorem ok_root_2_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_2.r T4_8.r T5_3.r suffix2708 = some suffix2709 := by decide +kernel

private theorem ok_root_2_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.l suffix2709 = some suffix2709 := by decide +kernel

private theorem ok_root_2_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.l T5_3.r suffix2709 = some suffix2709 := by decide +kernel

private theorem ok_root_2_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.l suffix2709 = some suffix2709 := by decide +kernel

private theorem ok_root_2_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.l T4_8.r T5_3.r suffix2709 = some suffix2709 := by decide +kernel

private theorem ok_root_2_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.l suffix2709 = some suffix2720 := by decide +kernel

private theorem ok_root_2_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.l T5_3.r suffix2720 = some suffix2721 := by decide +kernel

private theorem ok_root_2_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.l suffix2721 = some suffix2722 := by decide +kernel

private theorem ok_root_2_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_2.r T4_8.r T5_3.r suffix2722 = some suffix2723 := by decide +kernel

private theorem ok_root_2_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.l suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_2_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.l T5_3.r suffix2724 = some suffix2724 := by decide +kernel

private theorem ok_root_2_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.l suffix2724 = some suffix2724 := by decide +kernel

private theorem ok_root_2_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.l T4_8.r T5_3.r suffix2724 = some suffix2724 := by decide +kernel

private theorem ok_root_2_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.l suffix2724 = some suffix2738 := by decide +kernel

private theorem ok_root_2_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.l T5_3.r suffix2738 = some suffix2739 := by decide +kernel

private theorem ok_root_2_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.l suffix2739 = some suffix2740 := by decide +kernel

private theorem ok_root_2_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_2.r T4_8.r T5_3.r suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_2_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_3.l suffix2741 = some suffix2741 := by decide +kernel

private theorem ok_root_2_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.l T4_8.l T5_3.r suffix2741 = some suffix2741 := by decide +kernel

private theorem ok_root_2_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_3.l suffix2741 = some suffix2741 := by decide +kernel

private theorem ok_root_2_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.l T4_8.r T5_3.r suffix2741 = some suffix2741 := by decide +kernel

private theorem ok_root_2_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_3.l suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_2_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.r T4_8.l T5_3.r suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_2_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_3.l suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_2_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_2.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_2.r T4_8.r T5_3.r suffix2744 = some suffix2745 := by decide +kernel

private theorem ok_root_2_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_8.v).add T5_3.v) T1_11 T2_0 T3_2 T4_8 T5_3 suffix2419 = some suffix2745 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_2 T4_8 T5_3 suffix2420 = some suffix2745
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2425)
            · exact ok_root_2_8_3_b0
            · exact ok_root_2_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2426)
            · exact ok_root_2_8_3_b2
            · exact ok_root_2_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2683)
            · exact ok_root_2_8_3_b4
            · exact ok_root_2_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2708)
            · exact ok_root_2_8_3_b6
            · exact ok_root_2_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_2_8_3_b8
            · exact ok_root_2_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
            · exact ok_root_2_8_3_b10
            · exact ok_root_2_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
            · exact ok_root_2_8_3_b12
            · exact ok_root_2_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_2_8_3_b14
            · exact ok_root_2_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_2_8_3_b16
            · exact ok_root_2_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
            · exact ok_root_2_8_3_b18
            · exact ok_root_2_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2738)
            · exact ok_root_2_8_3_b20
            · exact ok_root_2_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
            · exact ok_root_2_8_3_b22
            · exact ok_root_2_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
            · exact ok_root_2_8_3_b24
            · exact ok_root_2_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
            · exact ok_root_2_8_3_b26
            · exact ok_root_2_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
            · exact ok_root_2_8_3_b28
            · exact ok_root_2_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
            · exact ok_root_2_8_3_b30
            · exact ok_root_2_8_3_b31

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix2745 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix2748 = some suffix2748 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2117 = some suffix2748 := by
  have h12 : allH [] run_root_2_8 suffix2748 = some suffix2748 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2748 = some suffix2751 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix14 = some suffix2751 := by
  have h12 : allH [] run_root_2 suffix2751 = some suffix2751 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add v.v) T1_11 T2_0 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix2751 = some suffix2751 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix2751 = some suffix2755 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_0 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix2755 = some suffix2755 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix2755 = some suffix2758 := by decide +kernel

private theorem ok_root_3_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.l T4_7.l T5_2.l suffix2759 = some suffix2765 := by decide +kernel

private theorem ok_root_3_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.l T4_7.l T5_2.r suffix2765 = some suffix2872 := by decide +kernel

private theorem ok_root_3_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.l T4_7.r T5_2.l suffix2872 = some suffix3031 := by decide +kernel

private theorem ok_root_3_7_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix3032 = some suffix3065 := by decide +kernel

private theorem ok_root_3_7_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix3065 = some suffix3098 := by decide +kernel

private theorem ok_root_3_7_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix3098 = some suffix3131 := by decide +kernel

private theorem ok_root_3_7_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix3131 = some suffix3164 := by decide +kernel

private theorem ok_root_3_7_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix3164 = some suffix3185 := by decide +kernel

private theorem ok_root_3_7_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix3185 = some suffix3210 := by decide +kernel

private theorem ok_root_3_7_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix3210 = some suffix3241 := by decide +kernel

private theorem ok_root_3_7_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix3241 = some suffix3274 := by decide +kernel

private theorem ok_root_3_7_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix3274 = some suffix3307 := by decide +kernel

private theorem ok_root_3_7_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix3307 = some suffix3340 := by decide +kernel

private theorem ok_root_3_7_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix3340 = some suffix3373 := by decide +kernel

private theorem ok_root_3_7_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix3373 = some suffix3406 := by decide +kernel

private theorem ok_root_3_7_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix3406 = some suffix3429 := by decide +kernel

private theorem ok_root_3_7_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix3429 = some suffix3454 := by decide +kernel

private theorem ok_root_3_7_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix3454 = some suffix3487 := by decide +kernel

private theorem ok_root_3_7_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix3487 = some suffix3520 := by decide +kernel

private theorem ok_root_3_7_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix3520 = some suffix3549 := by decide +kernel

private theorem ok_root_3_7_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix3549 = some suffix3582 := by decide +kernel

private theorem ok_root_3_7_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix3582 = some suffix3613 := by decide +kernel

private theorem ok_root_3_7_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix3613 = some suffix3646 := by decide +kernel

private theorem ok_root_3_7_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix3646 = some suffix3651 := by decide +kernel

private theorem ok_root_3_7_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix3651 = some suffix3652 := by decide +kernel

private theorem ok_root_3_7_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix3652 = some suffix3663 := by decide +kernel

private theorem ok_root_3_7_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix3663 = some suffix3692 := by decide +kernel

private theorem ok_root_3_7_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix3692 = some suffix3725 := by decide +kernel

private theorem ok_root_3_7_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix3725 = some suffix3758 := by decide +kernel

private theorem ok_root_3_7_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix3758 = some suffix3791 := by decide +kernel

private theorem ok_root_3_7_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix3791 = some suffix3824 := by decide +kernel

private theorem ok_root_3_7_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix3824 = some suffix3841 := by decide +kernel

private theorem ok_root_3_7_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix3841 = some suffix3866 := by decide +kernel

private theorem ok_root_3_7_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix3866 = some suffix3897 := by decide +kernel

private theorem ok_root_3_7_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix3897 = some suffix3930 := by decide +kernel

private theorem ok_root_3_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.l T4_7.r T5_2.r suffix3031 = some suffix3930 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_7.r T5_2.r suffix3032 = some suffix3930
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3520)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3274)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3065)
            · exact ok_root_3_7_2_b3_b0
            · exact ok_root_3_7_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_3_7_2_b3_b2
            · exact ok_root_3_7_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3185)
            · exact ok_root_3_7_2_b3_b4
            · exact ok_root_3_7_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_3_7_2_b3_b6
            · exact ok_root_3_7_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
            · exact ok_root_3_7_2_b3_b8
            · exact ok_root_3_7_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
            · exact ok_root_3_7_2_b3_b10
            · exact ok_root_3_7_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3429)
            · exact ok_root_3_7_2_b3_b12
            · exact ok_root_3_7_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_3_7_2_b3_b14
            · exact ok_root_3_7_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3549)
            · exact ok_root_3_7_2_b3_b16
            · exact ok_root_3_7_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
            · exact ok_root_3_7_2_b3_b18
            · exact ok_root_3_7_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3652)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_3_7_2_b3_b20
            · exact ok_root_3_7_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3663)
            · exact ok_root_3_7_2_b3_b22
            · exact ok_root_3_7_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3725)
            · exact ok_root_3_7_2_b3_b24
            · exact ok_root_3_7_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3791)
            · exact ok_root_3_7_2_b3_b26
            · exact ok_root_3_7_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3841)
            · exact ok_root_3_7_2_b3_b28
            · exact ok_root_3_7_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_3_7_2_b3_b30
            · exact ok_root_3_7_2_b3_b31

private theorem ok_root_3_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.r T4_7.l T5_2.l suffix3930 = some suffix3930 := by decide +kernel

private theorem ok_root_3_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.r T4_7.l T5_2.r suffix3930 = some suffix3931 := by decide +kernel

private theorem ok_root_3_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.r T4_7.r T5_2.l suffix3931 = some suffix3935 := by decide +kernel

private theorem ok_root_3_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.r T4_7.r T5_2.r suffix3935 = some suffix4014 := by decide +kernel

private theorem ok_root_3_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.l T4_7.l T5_2.l suffix4014 = some suffix4017 := by decide +kernel

private theorem ok_root_3_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.l T4_7.l T5_2.r suffix4017 = some suffix4026 := by decide +kernel

private theorem ok_root_3_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.l T4_7.r T5_2.l suffix4026 = some suffix4035 := by decide +kernel

private theorem ok_root_3_7_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix4036 = some suffix4050 := by decide +kernel

private theorem ok_root_3_7_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix4050 = some suffix4051 := by decide +kernel

private theorem ok_root_3_7_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix4051 = some suffix4074 := by decide +kernel

private theorem ok_root_3_7_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix4074 = some suffix4107 := by decide +kernel

private theorem ok_root_3_7_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix4107 = some suffix4112 := by decide +kernel

private theorem ok_root_3_7_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix4112 = some suffix4113 := by decide +kernel

private theorem ok_root_3_7_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix4113 = some suffix4137 := by decide +kernel

private theorem ok_root_3_7_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix4137 = some suffix4170 := by decide +kernel

private theorem ok_root_3_7_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix4170 = some suffix4170 := by decide +kernel

private theorem ok_root_3_7_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix4170 = some suffix4171 := by decide +kernel

private theorem ok_root_3_7_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix4171 = some suffix4172 := by decide +kernel

private theorem ok_root_3_7_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix4172 = some suffix4173 := by decide +kernel

private theorem ok_root_3_7_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix4173 = some suffix4173 := by decide +kernel

private theorem ok_root_3_7_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix4173 = some suffix4174 := by decide +kernel

private theorem ok_root_3_7_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix4174 = some suffix4175 := by decide +kernel

private theorem ok_root_3_7_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix4175 = some suffix4176 := by decide +kernel

private theorem ok_root_3_7_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_7.r.l T5_2.r.l suffix4176 = some suffix4195 := by decide +kernel

private theorem ok_root_3_7_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_7.r.l T5_2.r.r suffix4195 = some suffix4220 := by decide +kernel

private theorem ok_root_3_7_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_7.r.r T5_2.r.l suffix4220 = some suffix4247 := by decide +kernel

private theorem ok_root_3_7_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_7.r.r T5_2.r.r suffix4247 = some suffix4280 := by decide +kernel

private theorem ok_root_3_7_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_7.r.l T5_2.r.l suffix4280 = some suffix4290 := by decide +kernel

private theorem ok_root_3_7_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_7.r.l T5_2.r.r suffix4290 = some suffix4307 := by decide +kernel

private theorem ok_root_3_7_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_7.r.r T5_2.r.l suffix4307 = some suffix4336 := by decide +kernel

private theorem ok_root_3_7_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_7.r.r T5_2.r.r suffix4336 = some suffix4369 := by decide +kernel

private theorem ok_root_3_7_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_7.r.l T5_2.r.l suffix4369 = some suffix4370 := by decide +kernel

private theorem ok_root_3_7_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_7.r.l T5_2.r.r suffix4370 = some suffix4371 := by decide +kernel

private theorem ok_root_3_7_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_7.r.r T5_2.r.l suffix4371 = some suffix4372 := by decide +kernel

private theorem ok_root_3_7_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_7.r.r T5_2.r.r suffix4372 = some suffix4373 := by decide +kernel

private theorem ok_root_3_7_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_7.r.l T5_2.r.l suffix4373 = some suffix4374 := by decide +kernel

private theorem ok_root_3_7_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_7.r.l T5_2.r.r suffix4374 = some suffix4375 := by decide +kernel

private theorem ok_root_3_7_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_7.r.r T5_2.r.l suffix4375 = some suffix4376 := by decide +kernel

private theorem ok_root_3_7_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_7.r.r T5_2.r.r suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_3_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.l T4_7.r T5_2.r suffix4035 = some suffix4377 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.l T4_7.r T5_2.r suffix4036 = some suffix4377
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
            · exact ok_root_3_7_2_b11_b0
            · exact ok_root_3_7_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4074)
            · exact ok_root_3_7_2_b11_b2
            · exact ok_root_3_7_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4112)
            · exact ok_root_3_7_2_b11_b4
            · exact ok_root_3_7_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_3_7_2_b11_b6
            · exact ok_root_3_7_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
            · exact ok_root_3_7_2_b11_b8
            · exact ok_root_3_7_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
            · exact ok_root_3_7_2_b11_b10
            · exact ok_root_3_7_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4173)
            · exact ok_root_3_7_2_b11_b12
            · exact ok_root_3_7_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_3_7_2_b11_b14
            · exact ok_root_3_7_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4369)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4195)
            · exact ok_root_3_7_2_b11_b16
            · exact ok_root_3_7_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_7_2_b11_b18
            · exact ok_root_3_7_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
            · exact ok_root_3_7_2_b11_b20
            · exact ok_root_3_7_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
            · exact ok_root_3_7_2_b11_b22
            · exact ok_root_3_7_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4370)
            · exact ok_root_3_7_2_b11_b24
            · exact ok_root_3_7_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_3_7_2_b11_b26
            · exact ok_root_3_7_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4374)
            · exact ok_root_3_7_2_b11_b28
            · exact ok_root_3_7_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_3_7_2_b11_b30
            · exact ok_root_3_7_2_b11_b31

private theorem ok_root_3_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.r T4_7.l T5_2.l suffix4377 = some suffix4377 := by decide +kernel

private theorem ok_root_3_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.r T4_7.l T5_2.r suffix4377 = some suffix4378 := by decide +kernel

private theorem ok_root_3_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.r T4_7.r T5_2.l suffix4378 = some suffix4381 := by decide +kernel

private theorem ok_root_3_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.r T4_7.r T5_2.r suffix4381 = some suffix4453 := by decide +kernel

private theorem ok_root_3_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.l T4_7.l T5_2.l suffix4453 = some suffix4454 := by decide +kernel

private theorem ok_root_3_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.l T4_7.l T5_2.r suffix4454 = some suffix4459 := by decide +kernel

private theorem ok_root_3_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.l T4_7.r T5_2.l suffix4459 = some suffix4465 := by decide +kernel

private theorem ok_root_3_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.l T4_7.r T5_2.r suffix4465 = some suffix4587 := by decide +kernel

private theorem ok_root_3_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.r T4_7.l T5_2.l suffix4587 = some suffix4587 := by decide +kernel

private theorem ok_root_3_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.r T4_7.l T5_2.r suffix4587 = some suffix4587 := by decide +kernel

private theorem ok_root_3_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.r T4_7.r T5_2.l suffix4587 = some suffix4587 := by decide +kernel

private theorem ok_root_3_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.r T4_7.r T5_2.r suffix4587 = some suffix4589 := by decide +kernel

private theorem ok_root_3_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.l T4_7.l T5_2.l suffix4589 = some suffix4590 := by decide +kernel

private theorem ok_root_3_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.l T4_7.l T5_2.r suffix4590 = some suffix4593 := by decide +kernel

private theorem ok_root_3_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.l T4_7.r T5_2.l suffix4593 = some suffix4597 := by decide +kernel

private theorem ok_root_3_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.l T4_7.r T5_2.r suffix4597 = some suffix4704 := by decide +kernel

private theorem ok_root_3_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_7.l T5_2.l suffix4704 = some suffix4704 := by decide +kernel

private theorem ok_root_3_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_7.l T5_2.r suffix4704 = some suffix4705 := by decide +kernel

private theorem ok_root_3_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_7.r T5_2.l suffix4705 = some suffix4706 := by decide +kernel

private theorem ok_root_3_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_7.r T5_2.r suffix4706 = some suffix4726 := by decide +kernel

private theorem ok_root_3_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_7.v).add T5_2.v) T1_11 T2_0 T3_3 T4_7 T5_2 suffix2758 = some suffix4726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_3 T4_7 T5_2 suffix2759 = some suffix4726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4453)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
            · exact ok_root_3_7_2_b0
            · exact ok_root_3_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_3_7_2_b2
            · exact ok_root_3_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3930)
            · exact ok_root_3_7_2_b4
            · exact ok_root_3_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3935)
            · exact ok_root_3_7_2_b6
            · exact ok_root_3_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4017)
            · exact ok_root_3_7_2_b8
            · exact ok_root_3_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_3_7_2_b10
            · exact ok_root_3_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_3_7_2_b12
            · exact ok_root_3_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4381)
            · exact ok_root_3_7_2_b14
            · exact ok_root_3_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4454)
            · exact ok_root_3_7_2_b16
            · exact ok_root_3_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4465)
            · exact ok_root_3_7_2_b18
            · exact ok_root_3_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_3_7_2_b20
            · exact ok_root_3_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4587)
            · exact ok_root_3_7_2_b22
            · exact ok_root_3_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4590)
            · exact ok_root_3_7_2_b24
            · exact ok_root_3_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_3_7_2_b26
            · exact ok_root_3_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
            · exact ok_root_3_7_2_b28
            · exact ok_root_3_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4706)
            · exact ok_root_3_7_2_b30
            · exact ok_root_3_7_2_b31

private theorem ok_root_3_7_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.l T4_7.l T5_3.l suffix4727 = some suffix4732 := by decide +kernel

private theorem ok_root_3_7_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_7.l T5_3.r suffix4732 = some suffix4732 := by decide +kernel

private theorem ok_root_3_7_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.l T5_3.l.l suffix4733 = some suffix4766 := by decide +kernel

private theorem ok_root_3_7_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.l T5_3.l.r suffix4766 = some suffix4767 := by decide +kernel

private theorem ok_root_3_7_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.r T5_3.l.l suffix4767 = some suffix4800 := by decide +kernel

private theorem ok_root_3_7_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_7.r.r T5_3.l.r suffix4800 = some suffix4801 := by decide +kernel

private theorem ok_root_3_7_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.l T5_3.l.l suffix4801 = some suffix4802 := by decide +kernel

private theorem ok_root_3_7_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.l T5_3.l.r suffix4802 = some suffix4803 := by decide +kernel

private theorem ok_root_3_7_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.r T5_3.l.l suffix4803 = some suffix4836 := by decide +kernel

private theorem ok_root_3_7_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_7.r.r T5_3.l.r suffix4836 = some suffix4837 := by decide +kernel

private theorem ok_root_3_7_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.l T5_3.l.l suffix4837 = some suffix4866 := by decide +kernel

private theorem ok_root_3_7_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.l T5_3.l.r suffix4866 = some suffix4867 := by decide +kernel

private theorem ok_root_3_7_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.r T5_3.l.l suffix4867 = some suffix4900 := by decide +kernel

private theorem ok_root_3_7_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_7.r.r T5_3.l.r suffix4900 = some suffix4901 := by decide +kernel

private theorem ok_root_3_7_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.l T5_3.l.l suffix4901 = some suffix4902 := by decide +kernel

private theorem ok_root_3_7_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.l T5_3.l.r suffix4902 = some suffix4903 := by decide +kernel

private theorem ok_root_3_7_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.r T5_3.l.l suffix4903 = some suffix4936 := by decide +kernel

private theorem ok_root_3_7_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_7.r.r T5_3.l.r suffix4936 = some suffix4937 := by decide +kernel

private theorem ok_root_3_7_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.l T5_3.l.l suffix4937 = some suffix4938 := by decide +kernel

private theorem ok_root_3_7_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.l T5_3.l.r suffix4938 = some suffix4939 := by decide +kernel

private theorem ok_root_3_7_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.r T5_3.l.l suffix4939 = some suffix4972 := by decide +kernel

private theorem ok_root_3_7_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_7.r.r T5_3.l.r suffix4972 = some suffix4973 := by decide +kernel

private theorem ok_root_3_7_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.l T5_3.l.l suffix4973 = some suffix4974 := by decide +kernel

private theorem ok_root_3_7_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.l T5_3.l.r suffix4974 = some suffix4974 := by decide +kernel

private theorem ok_root_3_7_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.r T5_3.l.l suffix4974 = some suffix5005 := by decide +kernel

private theorem ok_root_3_7_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_7.r.r T5_3.l.r suffix5005 = some suffix5006 := by decide +kernel

private theorem ok_root_3_7_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.l T5_3.l.l suffix5006 = some suffix5007 := by decide +kernel

private theorem ok_root_3_7_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.l T5_3.l.r suffix5007 = some suffix5008 := by decide +kernel

private theorem ok_root_3_7_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.r T5_3.l.l suffix5008 = some suffix5041 := by decide +kernel

private theorem ok_root_3_7_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_7.r.r T5_3.l.r suffix5041 = some suffix5042 := by decide +kernel

private theorem ok_root_3_7_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.l T5_3.l.l suffix5042 = some suffix5043 := by decide +kernel

private theorem ok_root_3_7_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.l T5_3.l.r suffix5043 = some suffix5044 := by decide +kernel

private theorem ok_root_3_7_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.r T5_3.l.l suffix5044 = some suffix5077 := by decide +kernel

private theorem ok_root_3_7_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_7.r.r T5_3.l.r suffix5077 = some suffix5078 := by decide +kernel

private theorem ok_root_3_7_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.l T4_7.r T5_3.l suffix4732 = some suffix5078 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_7.r T5_3.l suffix4733 = some suffix5078
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_3_7_3_b2_b0
            · exact ok_root_3_7_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4800)
            · exact ok_root_3_7_3_b2_b2
            · exact ok_root_3_7_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4802)
            · exact ok_root_3_7_3_b2_b4
            · exact ok_root_3_7_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4836)
            · exact ok_root_3_7_3_b2_b6
            · exact ok_root_3_7_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
            · exact ok_root_3_7_3_b2_b8
            · exact ok_root_3_7_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
            · exact ok_root_3_7_3_b2_b10
            · exact ok_root_3_7_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4902)
            · exact ok_root_3_7_3_b2_b12
            · exact ok_root_3_7_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4936)
            · exact ok_root_3_7_3_b2_b14
            · exact ok_root_3_7_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4939)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4938)
            · exact ok_root_3_7_3_b2_b16
            · exact ok_root_3_7_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
            · exact ok_root_3_7_3_b2_b18
            · exact ok_root_3_7_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4974)
            · exact ok_root_3_7_3_b2_b20
            · exact ok_root_3_7_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_3_7_3_b2_b22
            · exact ok_root_3_7_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5007)
            · exact ok_root_3_7_3_b2_b24
            · exact ok_root_3_7_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_3_7_3_b2_b26
            · exact ok_root_3_7_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
            · exact ok_root_3_7_3_b2_b28
            · exact ok_root_3_7_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_3_7_3_b2_b30
            · exact ok_root_3_7_3_b2_b31

private theorem ok_root_3_7_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_7.r T5_3.r suffix5078 = some suffix5079 := by decide +kernel

private theorem ok_root_3_7_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.r T4_7.l T5_3.l suffix5079 = some suffix5079 := by decide +kernel

private theorem ok_root_3_7_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.r T4_7.l T5_3.r suffix5079 = some suffix5079 := by decide +kernel

private theorem ok_root_3_7_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.r T4_7.r T5_3.l suffix5079 = some suffix5092 := by decide +kernel

private theorem ok_root_3_7_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.r T4_7.r T5_3.r suffix5092 = some suffix5093 := by decide +kernel

private theorem ok_root_3_7_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.l T4_7.l T5_3.l suffix5093 = some suffix5094 := by decide +kernel

private theorem ok_root_3_7_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.l T4_7.l T5_3.r suffix5094 = some suffix5094 := by decide +kernel

private theorem ok_root_3_7_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.l T4_7.r T5_3.l suffix5094 = some suffix5209 := by decide +kernel

private theorem ok_root_3_7_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.l T4_7.r T5_3.r suffix5209 = some suffix5210 := by decide +kernel

private theorem ok_root_3_7_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.r T4_7.l T5_3.l suffix5210 = some suffix5211 := by decide +kernel

private theorem ok_root_3_7_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.r T4_7.l T5_3.r suffix5211 = some suffix5211 := by decide +kernel

private theorem ok_root_3_7_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.r T4_7.r T5_3.l suffix5211 = some suffix5224 := by decide +kernel

private theorem ok_root_3_7_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.r T4_7.r T5_3.r suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_3_7_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.l T4_7.l T5_3.l suffix5225 = some suffix5226 := by decide +kernel

private theorem ok_root_3_7_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.l T4_7.l T5_3.r suffix5226 = some suffix5226 := by decide +kernel

private theorem ok_root_3_7_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.l T4_7.r T5_3.l suffix5226 = some suffix5242 := by decide +kernel

private theorem ok_root_3_7_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.l T4_7.r T5_3.r suffix5242 = some suffix5243 := by decide +kernel

private theorem ok_root_3_7_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.r T4_7.l T5_3.l suffix5243 = some suffix5243 := by decide +kernel

private theorem ok_root_3_7_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.r T4_7.l T5_3.r suffix5243 = some suffix5243 := by decide +kernel

private theorem ok_root_3_7_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.r T4_7.r T5_3.l suffix5243 = some suffix5246 := by decide +kernel

private theorem ok_root_3_7_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.r T4_7.r T5_3.r suffix5246 = some suffix5246 := by decide +kernel

private theorem ok_root_3_7_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.l T4_7.l T5_3.l suffix5246 = some suffix5247 := by decide +kernel

private theorem ok_root_3_7_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.l T4_7.l T5_3.r suffix5247 = some suffix5247 := by decide +kernel

private theorem ok_root_3_7_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.l T4_7.r T5_3.l suffix5247 = some suffix5264 := by decide +kernel

private theorem ok_root_3_7_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.l T4_7.r T5_3.r suffix5264 = some suffix5265 := by decide +kernel

private theorem ok_root_3_7_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.r T4_7.l T5_3.l suffix5265 = some suffix5265 := by decide +kernel

private theorem ok_root_3_7_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.r T4_7.l T5_3.r suffix5265 = some suffix5265 := by decide +kernel

private theorem ok_root_3_7_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.r T4_7.r T5_3.l suffix5265 = some suffix5273 := by decide +kernel

private theorem ok_root_3_7_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.r T4_7.r T5_3.r suffix5273 = some suffix5274 := by decide +kernel

private theorem ok_root_3_7_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_7.v).add T5_3.v) T1_11 T2_0 T3_3 T4_7 T5_3 suffix4726 = some suffix5274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_3 T4_7 T5_3 suffix4727 = some suffix5274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
            · exact ok_root_3_7_3_b0
            · exact ok_root_3_7_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
            · exact ok_root_3_7_3_b2
            · exact ok_root_3_7_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_3_7_3_b4
            · exact ok_root_3_7_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5092)
            · exact ok_root_3_7_3_b6
            · exact ok_root_3_7_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5094)
            · exact ok_root_3_7_3_b8
            · exact ok_root_3_7_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5209)
            · exact ok_root_3_7_3_b10
            · exact ok_root_3_7_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_3_7_3_b12
            · exact ok_root_3_7_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
            · exact ok_root_3_7_3_b14
            · exact ok_root_3_7_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
            · exact ok_root_3_7_3_b16
            · exact ok_root_3_7_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
            · exact ok_root_3_7_3_b18
            · exact ok_root_3_7_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
            · exact ok_root_3_7_3_b20
            · exact ok_root_3_7_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_3_7_3_b22
            · exact ok_root_3_7_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
            · exact ok_root_3_7_3_b24
            · exact ok_root_3_7_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5264)
            · exact ok_root_3_7_3_b26
            · exact ok_root_3_7_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
            · exact ok_root_3_7_3_b28
            · exact ok_root_3_7_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5273)
            · exact ok_root_3_7_3_b30
            · exact ok_root_3_7_3_b31

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix5274 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix2755 = some suffix5275 := by
  have h12 : allH [] run_root_3_7 suffix5275 = some suffix5275 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

private noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_0 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix5275 = some suffix5276 := by decide +kernel

private theorem ok_root_3_8_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_2.l suffix5277 = some suffix5290 := by decide +kernel

private theorem ok_root_3_8_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix5291 = some suffix5324 := by decide +kernel

private theorem ok_root_3_8_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix5324 = some suffix5357 := by decide +kernel

private theorem ok_root_3_8_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix5357 = some suffix5358 := by decide +kernel

private theorem ok_root_3_8_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix5358 = some suffix5391 := by decide +kernel

private theorem ok_root_3_8_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix5391 = some suffix5424 := by decide +kernel

private theorem ok_root_3_8_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix5424 = some suffix5457 := by decide +kernel

private theorem ok_root_3_8_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix5457 = some suffix5458 := by decide +kernel

private theorem ok_root_3_8_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix5458 = some suffix5491 := by decide +kernel

private theorem ok_root_3_8_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix5491 = some suffix5524 := by decide +kernel

private theorem ok_root_3_8_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix5524 = some suffix5557 := by decide +kernel

private theorem ok_root_3_8_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix5557 = some suffix5558 := by decide +kernel

private theorem ok_root_3_8_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix5558 = some suffix5591 := by decide +kernel

private theorem ok_root_3_8_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix5591 = some suffix5624 := by decide +kernel

private theorem ok_root_3_8_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix5624 = some suffix5657 := by decide +kernel

private theorem ok_root_3_8_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix5657 = some suffix5682 := by decide +kernel

private theorem ok_root_3_8_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix5682 = some suffix5715 := by decide +kernel

private theorem ok_root_3_8_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.l suffix5715 = some suffix5746 := by decide +kernel

private theorem ok_root_3_8_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_2.r.r suffix5746 = some suffix5779 := by decide +kernel

private theorem ok_root_3_8_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.l suffix5779 = some suffix5780 := by decide +kernel

private theorem ok_root_3_8_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_2.r.r suffix5780 = some suffix5812 := by decide +kernel

private theorem ok_root_3_8_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.l suffix5812 = some suffix5829 := by decide +kernel

private theorem ok_root_3_8_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_2.r.r suffix5829 = some suffix5860 := by decide +kernel

private theorem ok_root_3_8_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.l suffix5860 = some suffix5861 := by decide +kernel

private theorem ok_root_3_8_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_2.r.r suffix5861 = some suffix5893 := by decide +kernel

private theorem ok_root_3_8_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.l suffix5893 = some suffix5925 := by decide +kernel

private theorem ok_root_3_8_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_2.r.r suffix5925 = some suffix5958 := by decide +kernel

private theorem ok_root_3_8_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.l suffix5958 = some suffix5959 := by decide +kernel

private theorem ok_root_3_8_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_2.r.r suffix5959 = some suffix5991 := by decide +kernel

private theorem ok_root_3_8_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.l suffix5991 = some suffix6022 := by decide +kernel

private theorem ok_root_3_8_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_2.r.r suffix6022 = some suffix6055 := by decide +kernel

private theorem ok_root_3_8_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.l suffix6055 = some suffix6074 := by decide +kernel

private theorem ok_root_3_8_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_2.r.r suffix6074 = some suffix6107 := by decide +kernel

private theorem ok_root_3_8_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_2.r suffix5290 = some suffix6107 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_8.l T5_2.r suffix5291 = some suffix6107
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5715)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5324)
            · exact ok_root_3_8_2_b1_b0
            · exact ok_root_3_8_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5358)
            · exact ok_root_3_8_2_b1_b2
            · exact ok_root_3_8_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
            · exact ok_root_3_8_2_b1_b4
            · exact ok_root_3_8_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5458)
            · exact ok_root_3_8_2_b1_b6
            · exact ok_root_3_8_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5524)
            · exact ok_root_3_8_2_b1_b8
            · exact ok_root_3_8_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
            · exact ok_root_3_8_2_b1_b10
            · exact ok_root_3_8_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5624)
            · exact ok_root_3_8_2_b1_b12
            · exact ok_root_3_8_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
            · exact ok_root_3_8_2_b1_b14
            · exact ok_root_3_8_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5746)
            · exact ok_root_3_8_2_b1_b16
            · exact ok_root_3_8_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5780)
            · exact ok_root_3_8_2_b1_b18
            · exact ok_root_3_8_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5829)
            · exact ok_root_3_8_2_b1_b20
            · exact ok_root_3_8_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5861)
            · exact ok_root_3_8_2_b1_b22
            · exact ok_root_3_8_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_3_8_2_b1_b24
            · exact ok_root_3_8_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5959)
            · exact ok_root_3_8_2_b1_b26
            · exact ok_root_3_8_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_3_8_2_b1_b28
            · exact ok_root_3_8_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_3_8_2_b1_b30
            · exact ok_root_3_8_2_b1_b31

private theorem ok_root_3_8_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.l T4_8.r T5_2.l suffix6107 = some suffix6108 := by decide +kernel

private theorem ok_root_3_8_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.l T4_8.r T5_2.r suffix6108 = some suffix6145 := by decide +kernel

private theorem ok_root_3_8_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.r T4_8.l T5_2.l suffix6145 = some suffix6150 := by decide +kernel

private theorem ok_root_3_8_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.l T5_2.r.l suffix6151 = some suffix6152 := by decide +kernel

private theorem ok_root_3_8_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.l T5_2.r.r suffix6152 = some suffix6182 := by decide +kernel

private theorem ok_root_3_8_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.r T5_2.r.l suffix6182 = some suffix6183 := by decide +kernel

private theorem ok_root_3_8_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.r T5_2.r.r suffix6183 = some suffix6216 := by decide +kernel

private theorem ok_root_3_8_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.l T5_2.r.l suffix6216 = some suffix6216 := by decide +kernel

private theorem ok_root_3_8_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.l T5_2.r.r suffix6216 = some suffix6217 := by decide +kernel

private theorem ok_root_3_8_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.r T5_2.r.l suffix6217 = some suffix6218 := by decide +kernel

private theorem ok_root_3_8_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.r T5_2.r.r suffix6218 = some suffix6219 := by decide +kernel

private theorem ok_root_3_8_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.l T5_2.r.l suffix6219 = some suffix6244 := by decide +kernel

private theorem ok_root_3_8_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.l T5_2.r.r suffix6244 = some suffix6277 := by decide +kernel

private theorem ok_root_3_8_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.r T5_2.r.l suffix6277 = some suffix6294 := by decide +kernel

private theorem ok_root_3_8_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.r T5_2.r.r suffix6294 = some suffix6327 := by decide +kernel

private theorem ok_root_3_8_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.l T5_2.r.l suffix6327 = some suffix6328 := by decide +kernel

private theorem ok_root_3_8_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.l T5_2.r.r suffix6328 = some suffix6329 := by decide +kernel

private theorem ok_root_3_8_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.r T5_2.r.l suffix6329 = some suffix6330 := by decide +kernel

private theorem ok_root_3_8_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.r T5_2.r.r suffix6330 = some suffix6331 := by decide +kernel

private theorem ok_root_3_8_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.l T5_2.r.l suffix6331 = some suffix6332 := by decide +kernel

private theorem ok_root_3_8_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.l T5_2.r.r suffix6332 = some suffix6333 := by decide +kernel

private theorem ok_root_3_8_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.r T5_2.r.l suffix6333 = some suffix6334 := by decide +kernel

private theorem ok_root_3_8_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.r T5_2.r.r suffix6334 = some suffix6335 := by decide +kernel

private theorem ok_root_3_8_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.l T5_2.r.l suffix6335 = some suffix6335 := by decide +kernel

private theorem ok_root_3_8_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.l T5_2.r.r suffix6335 = some suffix6336 := by decide +kernel

private theorem ok_root_3_8_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.r T5_2.r.l suffix6336 = some suffix6336 := by decide +kernel

private theorem ok_root_3_8_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.r T5_2.r.r suffix6336 = some suffix6337 := by decide +kernel

private theorem ok_root_3_8_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.l T5_2.r.l suffix6337 = some suffix6348 := by decide +kernel

private theorem ok_root_3_8_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.l T5_2.r.r suffix6348 = some suffix6378 := by decide +kernel

private theorem ok_root_3_8_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.r T5_2.r.l suffix6378 = some suffix6387 := by decide +kernel

private theorem ok_root_3_8_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.r T5_2.r.r suffix6387 = some suffix6418 := by decide +kernel

private theorem ok_root_3_8_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.l T5_2.r.l suffix6418 = some suffix6419 := by decide +kernel

private theorem ok_root_3_8_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.l T5_2.r.r suffix6419 = some suffix6420 := by decide +kernel

private theorem ok_root_3_8_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.r T5_2.r.l suffix6420 = some suffix6421 := by decide +kernel

private theorem ok_root_3_8_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.r T5_2.r.r suffix6421 = some suffix6422 := by decide +kernel

private theorem ok_root_3_8_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.r T4_8.l T5_2.r suffix6150 = some suffix6422 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.r T4_8.l T5_2.r suffix6151 = some suffix6422
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6331)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6152)
            · exact ok_root_3_8_2_b5_b0
            · exact ok_root_3_8_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6183)
            · exact ok_root_3_8_2_b5_b2
            · exact ok_root_3_8_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6216)
            · exact ok_root_3_8_2_b5_b4
            · exact ok_root_3_8_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6218)
            · exact ok_root_3_8_2_b5_b6
            · exact ok_root_3_8_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
            · exact ok_root_3_8_2_b5_b8
            · exact ok_root_3_8_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6294)
            · exact ok_root_3_8_2_b5_b10
            · exact ok_root_3_8_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6328)
            · exact ok_root_3_8_2_b5_b12
            · exact ok_root_3_8_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6330)
            · exact ok_root_3_8_2_b5_b14
            · exact ok_root_3_8_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
            · exact ok_root_3_8_2_b5_b16
            · exact ok_root_3_8_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
            · exact ok_root_3_8_2_b5_b18
            · exact ok_root_3_8_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
            · exact ok_root_3_8_2_b5_b20
            · exact ok_root_3_8_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_3_8_2_b5_b22
            · exact ok_root_3_8_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_3_8_2_b5_b24
            · exact ok_root_3_8_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
            · exact ok_root_3_8_2_b5_b26
            · exact ok_root_3_8_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
            · exact ok_root_3_8_2_b5_b28
            · exact ok_root_3_8_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6421)
            · exact ok_root_3_8_2_b5_b30
            · exact ok_root_3_8_2_b5_b31

private theorem ok_root_3_8_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_3.r T4_8.r T5_2.l suffix6422 = some suffix6423 := by decide +kernel

private theorem ok_root_3_8_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_3.r T4_8.r T5_2.r suffix6423 = some suffix6487 := by decide +kernel

private theorem ok_root_3_8_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.l T4_8.l T5_2.l suffix6487 = some suffix6492 := by decide +kernel

private theorem ok_root_3_8_2_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.l T5_2.r.l suffix6493 = some suffix6509 := by decide +kernel

private theorem ok_root_3_8_2_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.l T5_2.r.r suffix6509 = some suffix6541 := by decide +kernel

private theorem ok_root_3_8_2_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.r T5_2.r.l suffix6541 = some suffix6542 := by decide +kernel

private theorem ok_root_3_8_2_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.r T5_2.r.r suffix6542 = some suffix6543 := by decide +kernel

private theorem ok_root_3_8_2_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.l T5_2.r.l suffix6543 = some suffix6568 := by decide +kernel

private theorem ok_root_3_8_2_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.l T5_2.r.r suffix6568 = some suffix6601 := by decide +kernel

private theorem ok_root_3_8_2_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.r T5_2.r.l suffix6601 = some suffix6609 := by decide +kernel

private theorem ok_root_3_8_2_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.r T5_2.r.r suffix6609 = some suffix6641 := by decide +kernel

private theorem ok_root_3_8_2_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.l T5_2.r.l suffix6641 = some suffix6641 := by decide +kernel

private theorem ok_root_3_8_2_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.l T5_2.r.r suffix6641 = some suffix6642 := by decide +kernel

private theorem ok_root_3_8_2_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.r T5_2.r.l suffix6642 = some suffix6642 := by decide +kernel

private theorem ok_root_3_8_2_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.r T5_2.r.r suffix6642 = some suffix6643 := by decide +kernel

private theorem ok_root_3_8_2_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.l T5_2.r.l suffix6643 = some suffix6644 := by decide +kernel

private theorem ok_root_3_8_2_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.l T5_2.r.r suffix6644 = some suffix6645 := by decide +kernel

private theorem ok_root_3_8_2_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.r T5_2.r.l suffix6645 = some suffix6646 := by decide +kernel

private theorem ok_root_3_8_2_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.r T5_2.r.r suffix6646 = some suffix6647 := by decide +kernel

private theorem ok_root_3_8_2_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.l T5_2.r.l suffix6647 = some suffix6667 := by decide +kernel

private theorem ok_root_3_8_2_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.l T5_2.r.r suffix6667 = some suffix6700 := by decide +kernel

private theorem ok_root_3_8_2_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.r T5_2.r.l suffix6700 = some suffix6701 := by decide +kernel

private theorem ok_root_3_8_2_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.r T5_2.r.r suffix6701 = some suffix6702 := by decide +kernel

private theorem ok_root_3_8_2_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.l T5_2.r.l suffix6702 = some suffix6729 := by decide +kernel

private theorem ok_root_3_8_2_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.l T5_2.r.r suffix6729 = some suffix6762 := by decide +kernel

private theorem ok_root_3_8_2_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.r T5_2.r.l suffix6762 = some suffix6772 := by decide +kernel

private theorem ok_root_3_8_2_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.r T5_2.r.r suffix6772 = some suffix6805 := by decide +kernel

private theorem ok_root_3_8_2_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.l T5_2.r.l suffix6805 = some suffix6806 := by decide +kernel

private theorem ok_root_3_8_2_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.l T5_2.r.r suffix6806 = some suffix6807 := by decide +kernel

private theorem ok_root_3_8_2_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.r T5_2.r.l suffix6807 = some suffix6807 := by decide +kernel

private theorem ok_root_3_8_2_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.r T5_2.r.r suffix6807 = some suffix6808 := by decide +kernel

private theorem ok_root_3_8_2_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.l T5_2.r.l suffix6808 = some suffix6809 := by decide +kernel

private theorem ok_root_3_8_2_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.l T5_2.r.r suffix6809 = some suffix6830 := by decide +kernel

private theorem ok_root_3_8_2_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.r T5_2.r.l suffix6830 = some suffix6831 := by decide +kernel

private theorem ok_root_3_8_2_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.r T5_2.r.r suffix6831 = some suffix6843 := by decide +kernel

private theorem ok_root_3_8_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.l T4_8.l T5_2.r suffix6492 = some suffix6843 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.l T4_8.l T5_2.r suffix6493 = some suffix6843
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6647)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
            · exact ok_root_3_8_2_b9_b0
            · exact ok_root_3_8_2_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6542)
            · exact ok_root_3_8_2_b9_b2
            · exact ok_root_3_8_2_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6568)
            · exact ok_root_3_8_2_b9_b4
            · exact ok_root_3_8_2_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6609)
            · exact ok_root_3_8_2_b9_b6
            · exact ok_root_3_8_2_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
            · exact ok_root_3_8_2_b9_b8
            · exact ok_root_3_8_2_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_3_8_2_b9_b10
            · exact ok_root_3_8_2_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_3_8_2_b9_b12
            · exact ok_root_3_8_2_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6646)
            · exact ok_root_3_8_2_b9_b14
            · exact ok_root_3_8_2_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6805)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6667)
            · exact ok_root_3_8_2_b9_b16
            · exact ok_root_3_8_2_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6701)
            · exact ok_root_3_8_2_b9_b18
            · exact ok_root_3_8_2_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6729)
            · exact ok_root_3_8_2_b9_b20
            · exact ok_root_3_8_2_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
            · exact ok_root_3_8_2_b9_b22
            · exact ok_root_3_8_2_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6806)
            · exact ok_root_3_8_2_b9_b24
            · exact ok_root_3_8_2_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
            · exact ok_root_3_8_2_b9_b26
            · exact ok_root_3_8_2_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6809)
            · exact ok_root_3_8_2_b9_b28
            · exact ok_root_3_8_2_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6831)
            · exact ok_root_3_8_2_b9_b30
            · exact ok_root_3_8_2_b9_b31

private theorem ok_root_3_8_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.l T4_8.r T5_2.l suffix6843 = some suffix6843 := by decide +kernel

private theorem ok_root_3_8_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.l T4_8.r T5_2.r suffix6843 = some suffix6852 := by decide +kernel

private theorem ok_root_3_8_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.r T4_8.l T5_2.l suffix6852 = some suffix6855 := by decide +kernel

private theorem ok_root_3_8_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.l T5_2.r.l suffix6856 = some suffix6872 := by decide +kernel

private theorem ok_root_3_8_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.l T5_2.r.r suffix6872 = some suffix6905 := by decide +kernel

private theorem ok_root_3_8_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.r T5_2.r.l suffix6905 = some suffix6914 := by decide +kernel

private theorem ok_root_3_8_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.r T5_2.r.r suffix6914 = some suffix6947 := by decide +kernel

private theorem ok_root_3_8_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.l T5_2.r.l suffix6947 = some suffix6948 := by decide +kernel

private theorem ok_root_3_8_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.l T5_2.r.r suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_3_8_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.r T5_2.r.l suffix6949 = some suffix6950 := by decide +kernel

private theorem ok_root_3_8_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.r T5_2.r.r suffix6950 = some suffix6969 := by decide +kernel

private theorem ok_root_3_8_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.l T5_2.r.l suffix6969 = some suffix6970 := by decide +kernel

private theorem ok_root_3_8_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.l T5_2.r.r suffix6970 = some suffix6971 := by decide +kernel

private theorem ok_root_3_8_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.r T5_2.r.l suffix6971 = some suffix6972 := by decide +kernel

private theorem ok_root_3_8_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.r T5_2.r.r suffix6972 = some suffix6973 := by decide +kernel

private theorem ok_root_3_8_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.l T5_2.r.l suffix6973 = some suffix6973 := by decide +kernel

private theorem ok_root_3_8_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.l T5_2.r.r suffix6973 = some suffix6974 := by decide +kernel

private theorem ok_root_3_8_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.r T5_2.r.l suffix6974 = some suffix6975 := by decide +kernel

private theorem ok_root_3_8_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.r T5_2.r.r suffix6975 = some suffix6976 := by decide +kernel

private theorem ok_root_3_8_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.l T5_2.r.l suffix6976 = some suffix6994 := by decide +kernel

private theorem ok_root_3_8_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.l T5_2.r.r suffix6994 = some suffix7027 := by decide +kernel

private theorem ok_root_3_8_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.r T5_2.r.l suffix7027 = some suffix7039 := by decide +kernel

private theorem ok_root_3_8_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.r T5_2.r.r suffix7039 = some suffix7072 := by decide +kernel

private theorem ok_root_3_8_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.l T5_2.r.l suffix7072 = some suffix7073 := by decide +kernel

private theorem ok_root_3_8_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.l T5_2.r.r suffix7073 = some suffix7087 := by decide +kernel

private theorem ok_root_3_8_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.r T5_2.r.l suffix7087 = some suffix7088 := by decide +kernel

private theorem ok_root_3_8_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.r T5_2.r.r suffix7088 = some suffix7113 := by decide +kernel

private theorem ok_root_3_8_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.l T5_2.r.l suffix7113 = some suffix7114 := by decide +kernel

private theorem ok_root_3_8_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.l T5_2.r.r suffix7114 = some suffix7138 := by decide +kernel

private theorem ok_root_3_8_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.r T5_2.r.l suffix7138 = some suffix7139 := by decide +kernel

private theorem ok_root_3_8_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.r T5_2.r.r suffix7139 = some suffix7163 := by decide +kernel

private theorem ok_root_3_8_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.l T5_2.r.l suffix7163 = some suffix7164 := by decide +kernel

private theorem ok_root_3_8_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.l T5_2.r.r suffix7164 = some suffix7165 := by decide +kernel

private theorem ok_root_3_8_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.r T5_2.r.l suffix7165 = some suffix7166 := by decide +kernel

private theorem ok_root_3_8_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.r T5_2.r.r suffix7166 = some suffix7181 := by decide +kernel

private theorem ok_root_3_8_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.r T4_8.l T5_2.r suffix6855 = some suffix7181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.r T4_8.l T5_2.r suffix6856 = some suffix7181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6969)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6872)
            · exact ok_root_3_8_2_b13_b0
            · exact ok_root_3_8_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_3_8_2_b13_b2
            · exact ok_root_3_8_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
            · exact ok_root_3_8_2_b13_b4
            · exact ok_root_3_8_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
            · exact ok_root_3_8_2_b13_b6
            · exact ok_root_3_8_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
            · exact ok_root_3_8_2_b13_b8
            · exact ok_root_3_8_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6972)
            · exact ok_root_3_8_2_b13_b10
            · exact ok_root_3_8_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
            · exact ok_root_3_8_2_b13_b12
            · exact ok_root_3_8_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
            · exact ok_root_3_8_2_b13_b14
            · exact ok_root_3_8_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7113)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6994)
            · exact ok_root_3_8_2_b13_b16
            · exact ok_root_3_8_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7039)
            · exact ok_root_3_8_2_b13_b18
            · exact ok_root_3_8_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
            · exact ok_root_3_8_2_b13_b20
            · exact ok_root_3_8_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7088)
            · exact ok_root_3_8_2_b13_b22
            · exact ok_root_3_8_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7114)
            · exact ok_root_3_8_2_b13_b24
            · exact ok_root_3_8_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
            · exact ok_root_3_8_2_b13_b26
            · exact ok_root_3_8_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_3_8_2_b13_b28
            · exact ok_root_3_8_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7166)
            · exact ok_root_3_8_2_b13_b30
            · exact ok_root_3_8_2_b13_b31

private theorem ok_root_3_8_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.l T2_0.r T3_3.r T4_8.r T5_2.l suffix7181 = some suffix7182 := by decide +kernel

private theorem ok_root_3_8_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.l T2_0.r T3_3.r T4_8.r T5_2.r suffix7182 = some suffix7272 := by decide +kernel

private theorem ok_root_3_8_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.l T4_8.l T5_2.l suffix7272 = some suffix7275 := by decide +kernel

private theorem ok_root_3_8_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.l T4_8.l T5_2.r suffix7275 = some suffix7358 := by decide +kernel

private theorem ok_root_3_8_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.l T4_8.r T5_2.l suffix7358 = some suffix7358 := by decide +kernel

private theorem ok_root_3_8_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.l T4_8.r T5_2.r suffix7358 = some suffix7362 := by decide +kernel

private theorem ok_root_3_8_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.r T4_8.l T5_2.l suffix7362 = some suffix7362 := by decide +kernel

private theorem ok_root_3_8_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.r T4_8.l T5_2.r suffix7362 = some suffix7386 := by decide +kernel

private theorem ok_root_3_8_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.l T3_3.r T4_8.r T5_2.l suffix7386 = some suffix7386 := by decide +kernel

private theorem ok_root_3_8_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.l T3_3.r T4_8.r T5_2.r suffix7386 = some suffix7390 := by decide +kernel

private theorem ok_root_3_8_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.l T4_8.l T5_2.l suffix7390 = some suffix7392 := by decide +kernel

private theorem ok_root_3_8_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.l T4_8.l T5_2.r suffix7392 = some suffix7533 := by decide +kernel

private theorem ok_root_3_8_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.l T4_8.r T5_2.l suffix7533 = some suffix7533 := by decide +kernel

private theorem ok_root_3_8_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.l T4_8.r T5_2.r suffix7533 = some suffix7536 := by decide +kernel

private theorem ok_root_3_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.l suffix7536 = some suffix7537 := by decide +kernel

private theorem ok_root_3_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.r suffix7537 = some suffix7644 := by decide +kernel

private theorem ok_root_3_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.l suffix7644 = some suffix7644 := by decide +kernel

private theorem ok_root_3_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.r suffix7644 = some suffix7651 := by decide +kernel

private theorem ok_root_3_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_2.v) T1_11 T2_0 T3_3 T4_8 T5_2 suffix5276 = some suffix7651 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_3 T4_8 T5_2 suffix5277 = some suffix7651
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5290)
            · exact ok_root_3_8_2_b0
            · exact ok_root_3_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_3_8_2_b2
            · exact ok_root_3_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6150)
            · exact ok_root_3_8_2_b4
            · exact ok_root_3_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
            · exact ok_root_3_8_2_b6
            · exact ok_root_3_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_3_8_2_b8
            · exact ok_root_3_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6843)
            · exact ok_root_3_8_2_b10
            · exact ok_root_3_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
            · exact ok_root_3_8_2_b12
            · exact ok_root_3_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7182)
            · exact ok_root_3_8_2_b14
            · exact ok_root_3_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_3_8_2_b16
            · exact ok_root_3_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
            · exact ok_root_3_8_2_b18
            · exact ok_root_3_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
            · exact ok_root_3_8_2_b20
            · exact ok_root_3_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
            · exact ok_root_3_8_2_b22
            · exact ok_root_3_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
            · exact ok_root_3_8_2_b24
            · exact ok_root_3_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_3_8_2_b26
            · exact ok_root_3_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7537)
            · exact ok_root_3_8_2_b28
            · exact ok_root_3_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
            · exact ok_root_3_8_2_b30
            · exact ok_root_3_8_2_b31

private theorem ok_root_3_8_3_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix7653 = some suffix7686 := by decide +kernel

private theorem ok_root_3_8_3_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix7686 = some suffix7719 := by decide +kernel

private theorem ok_root_3_8_3_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix7719 = some suffix7752 := by decide +kernel

private theorem ok_root_3_8_3_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix7752 = some suffix7785 := by decide +kernel

private theorem ok_root_3_8_3_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix7785 = some suffix7818 := by decide +kernel

private theorem ok_root_3_8_3_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix7818 = some suffix7851 := by decide +kernel

private theorem ok_root_3_8_3_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix7851 = some suffix7884 := by decide +kernel

private theorem ok_root_3_8_3_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix7884 = some suffix7917 := by decide +kernel

private theorem ok_root_3_8_3_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix7917 = some suffix7950 := by decide +kernel

private theorem ok_root_3_8_3_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix7950 = some suffix7983 := by decide +kernel

private theorem ok_root_3_8_3_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix7983 = some suffix8016 := by decide +kernel

private theorem ok_root_3_8_3_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix8016 = some suffix8049 := by decide +kernel

private theorem ok_root_3_8_3_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix8049 = some suffix8082 := by decide +kernel

private theorem ok_root_3_8_3_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix8082 = some suffix8115 := by decide +kernel

private theorem ok_root_3_8_3_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix8115 = some suffix8148 := by decide +kernel

private theorem ok_root_3_8_3_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix8148 = some suffix8181 := by decide +kernel

private theorem ok_root_3_8_3_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix8181 = some suffix8214 := by decide +kernel

private theorem ok_root_3_8_3_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix8214 = some suffix8215 := by decide +kernel

private theorem ok_root_3_8_3_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix8215 = some suffix8248 := by decide +kernel

private theorem ok_root_3_8_3_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix8248 = some suffix8249 := by decide +kernel

private theorem ok_root_3_8_3_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix8249 = some suffix8282 := by decide +kernel

private theorem ok_root_3_8_3_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix8282 = some suffix8283 := by decide +kernel

private theorem ok_root_3_8_3_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix8283 = some suffix8316 := by decide +kernel

private theorem ok_root_3_8_3_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix8316 = some suffix8349 := by decide +kernel

private theorem ok_root_3_8_3_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix8349 = some suffix8382 := by decide +kernel

private theorem ok_root_3_8_3_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix8382 = some suffix8383 := by decide +kernel

private theorem ok_root_3_8_3_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix8383 = some suffix8416 := by decide +kernel

private theorem ok_root_3_8_3_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix8416 = some suffix8417 := by decide +kernel

private theorem ok_root_3_8_3_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix8417 = some suffix8450 := by decide +kernel

private theorem ok_root_3_8_3_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix8450 = some suffix8483 := by decide +kernel

private theorem ok_root_3_8_3_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix8483 = some suffix8516 := by decide +kernel

private theorem ok_root_3_8_3_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix8516 = some suffix8549 := by decide +kernel

private theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.l suffix7652 = some suffix8549 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.l suffix7653 = some suffix8549
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8181)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
            · exact ok_root_3_8_3_b0_b0
            · exact ok_root_3_8_3_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
            · exact ok_root_3_8_3_b0_b2
            · exact ok_root_3_8_3_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
            · exact ok_root_3_8_3_b0_b4
            · exact ok_root_3_8_3_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7884)
            · exact ok_root_3_8_3_b0_b6
            · exact ok_root_3_8_3_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
            · exact ok_root_3_8_3_b0_b8
            · exact ok_root_3_8_3_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_3_8_3_b0_b10
            · exact ok_root_3_8_3_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
            · exact ok_root_3_8_3_b0_b12
            · exact ok_root_3_8_3_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8148)
            · exact ok_root_3_8_3_b0_b14
            · exact ok_root_3_8_3_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8214)
            · exact ok_root_3_8_3_b0_b16
            · exact ok_root_3_8_3_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_3_8_3_b0_b18
            · exact ok_root_3_8_3_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
            · exact ok_root_3_8_3_b0_b20
            · exact ok_root_3_8_3_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8316)
            · exact ok_root_3_8_3_b0_b22
            · exact ok_root_3_8_3_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8382)
            · exact ok_root_3_8_3_b0_b24
            · exact ok_root_3_8_3_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8416)
            · exact ok_root_3_8_3_b0_b26
            · exact ok_root_3_8_3_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8450)
            · exact ok_root_3_8_3_b0_b28
            · exact ok_root_3_8_3_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
            · exact ok_root_3_8_3_b0_b30
            · exact ok_root_3_8_3_b0_b31

private theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.r suffix8549 = some suffix8575 := by decide +kernel

private theorem ok_root_3_8_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix8576 = some suffix8609 := by decide +kernel

private theorem ok_root_3_8_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix8609 = some suffix8642 := by decide +kernel

private theorem ok_root_3_8_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix8642 = some suffix8643 := by decide +kernel

private theorem ok_root_3_8_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix8643 = some suffix8644 := by decide +kernel

private theorem ok_root_3_8_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix8644 = some suffix8677 := by decide +kernel

private theorem ok_root_3_8_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix8677 = some suffix8710 := by decide +kernel

private theorem ok_root_3_8_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix8710 = some suffix8711 := by decide +kernel

private theorem ok_root_3_8_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix8711 = some suffix8712 := by decide +kernel

private theorem ok_root_3_8_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix8712 = some suffix8713 := by decide +kernel

private theorem ok_root_3_8_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix8713 = some suffix8714 := by decide +kernel

private theorem ok_root_3_8_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix8714 = some suffix8715 := by decide +kernel

private theorem ok_root_3_8_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix8715 = some suffix8716 := by decide +kernel

private theorem ok_root_3_8_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix8716 = some suffix8749 := by decide +kernel

private theorem ok_root_3_8_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix8749 = some suffix8782 := by decide +kernel

private theorem ok_root_3_8_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix8782 = some suffix8783 := by decide +kernel

private theorem ok_root_3_8_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix8783 = some suffix8784 := by decide +kernel

private theorem ok_root_3_8_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix8784 = some suffix8785 := by decide +kernel

private theorem ok_root_3_8_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix8785 = some suffix8786 := by decide +kernel

private theorem ok_root_3_8_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix8786 = some suffix8787 := by decide +kernel

private theorem ok_root_3_8_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix8787 = some suffix8788 := by decide +kernel

private theorem ok_root_3_8_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix8788 = some suffix8819 := by decide +kernel

private theorem ok_root_3_8_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix8819 = some suffix8851 := by decide +kernel

private theorem ok_root_3_8_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix8851 = some suffix8852 := by decide +kernel

private theorem ok_root_3_8_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix8852 = some suffix8853 := by decide +kernel

private theorem ok_root_3_8_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix8853 = some suffix8854 := by decide +kernel

private theorem ok_root_3_8_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix8854 = some suffix8855 := by decide +kernel

private theorem ok_root_3_8_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix8855 = some suffix8856 := by decide +kernel

private theorem ok_root_3_8_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix8856 = some suffix8857 := by decide +kernel

private theorem ok_root_3_8_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix8857 = some suffix8890 := by decide +kernel

private theorem ok_root_3_8_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix8890 = some suffix8923 := by decide +kernel

private theorem ok_root_3_8_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix8923 = some suffix8924 := by decide +kernel

private theorem ok_root_3_8_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix8924 = some suffix8925 := by decide +kernel

private theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.l T4_8.r T5_3.l suffix8575 = some suffix8925 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_8.r T5_3.l suffix8576 = some suffix8925
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8784)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8609)
            · exact ok_root_3_8_3_b2_b0
            · exact ok_root_3_8_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
            · exact ok_root_3_8_3_b2_b2
            · exact ok_root_3_8_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8677)
            · exact ok_root_3_8_3_b2_b4
            · exact ok_root_3_8_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8711)
            · exact ok_root_3_8_3_b2_b6
            · exact ok_root_3_8_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8713)
            · exact ok_root_3_8_3_b2_b8
            · exact ok_root_3_8_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_3_8_3_b2_b10
            · exact ok_root_3_8_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
            · exact ok_root_3_8_3_b2_b12
            · exact ok_root_3_8_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8783)
            · exact ok_root_3_8_3_b2_b14
            · exact ok_root_3_8_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8785)
            · exact ok_root_3_8_3_b2_b16
            · exact ok_root_3_8_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
            · exact ok_root_3_8_3_b2_b18
            · exact ok_root_3_8_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_3_8_3_b2_b20
            · exact ok_root_3_8_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
            · exact ok_root_3_8_3_b2_b22
            · exact ok_root_3_8_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8854)
            · exact ok_root_3_8_3_b2_b24
            · exact ok_root_3_8_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8856)
            · exact ok_root_3_8_3_b2_b26
            · exact ok_root_3_8_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_3_8_3_b2_b28
            · exact ok_root_3_8_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8924)
            · exact ok_root_3_8_3_b2_b30
            · exact ok_root_3_8_3_b2_b31

private theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_8.r T5_3.r suffix8925 = some suffix9022 := by decide +kernel

private theorem ok_root_3_8_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.l T5_3.l.l suffix9023 = some suffix9055 := by decide +kernel

private theorem ok_root_3_8_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.l T5_3.l.r suffix9055 = some suffix9056 := by decide +kernel

private theorem ok_root_3_8_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.r T5_3.l.l suffix9056 = some suffix9089 := by decide +kernel

private theorem ok_root_3_8_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.l.r T5_3.l.r suffix9089 = some suffix9122 := by decide +kernel

private theorem ok_root_3_8_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.l T5_3.l.l suffix9122 = some suffix9123 := by decide +kernel

private theorem ok_root_3_8_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.l T5_3.l.r suffix9123 = some suffix9124 := by decide +kernel

private theorem ok_root_3_8_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.r T5_3.l.l suffix9124 = some suffix9125 := by decide +kernel

private theorem ok_root_3_8_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.l.r T5_3.l.r suffix9125 = some suffix9126 := by decide +kernel

private theorem ok_root_3_8_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.l T5_3.l.l suffix9126 = some suffix9159 := by decide +kernel

private theorem ok_root_3_8_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.l T5_3.l.r suffix9159 = some suffix9189 := by decide +kernel

private theorem ok_root_3_8_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.r T5_3.l.l suffix9189 = some suffix9222 := by decide +kernel

private theorem ok_root_3_8_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.l.r T5_3.l.r suffix9222 = some suffix9255 := by decide +kernel

private theorem ok_root_3_8_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.l T5_3.l.l suffix9255 = some suffix9256 := by decide +kernel

private theorem ok_root_3_8_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.l T5_3.l.r suffix9256 = some suffix9257 := by decide +kernel

private theorem ok_root_3_8_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.r T5_3.l.l suffix9257 = some suffix9287 := by decide +kernel

private theorem ok_root_3_8_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.l.r T5_3.l.r suffix9287 = some suffix9313 := by decide +kernel

private theorem ok_root_3_8_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.l T5_3.l.l suffix9313 = some suffix9314 := by decide +kernel

private theorem ok_root_3_8_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.l T5_3.l.r suffix9314 = some suffix9315 := by decide +kernel

private theorem ok_root_3_8_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.r T5_3.l.l suffix9315 = some suffix9345 := by decide +kernel

private theorem ok_root_3_8_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.l.r T5_3.l.r suffix9345 = some suffix9375 := by decide +kernel

private theorem ok_root_3_8_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.l T5_3.l.l suffix9375 = some suffix9376 := by decide +kernel

private theorem ok_root_3_8_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.l T5_3.l.r suffix9376 = some suffix9376 := by decide +kernel

private theorem ok_root_3_8_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.r T5_3.l.l suffix9376 = some suffix9377 := by decide +kernel

private theorem ok_root_3_8_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.l.r T5_3.l.r suffix9377 = some suffix9378 := by decide +kernel

private theorem ok_root_3_8_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.l T5_3.l.l suffix9378 = some suffix9411 := by decide +kernel

private theorem ok_root_3_8_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.l T5_3.l.r suffix9411 = some suffix9412 := by decide +kernel

private theorem ok_root_3_8_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.r T5_3.l.l suffix9412 = some suffix9445 := by decide +kernel

private theorem ok_root_3_8_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.l.r T5_3.l.r suffix9445 = some suffix9478 := by decide +kernel

private theorem ok_root_3_8_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.l T5_3.l.l suffix9478 = some suffix9479 := by decide +kernel

private theorem ok_root_3_8_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.l T5_3.l.r suffix9479 = some suffix9480 := by decide +kernel

private theorem ok_root_3_8_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.r T5_3.l.l suffix9480 = some suffix9506 := by decide +kernel

private theorem ok_root_3_8_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.l.r T5_3.l.r suffix9506 = some suffix9528 := by decide +kernel

private theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.r T4_8.l T5_3.l suffix9022 = some suffix9528 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.r T4_8.l T5_3.l suffix9023 = some suffix9528
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9313)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9055)
            · exact ok_root_3_8_3_b4_b0
            · exact ok_root_3_8_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_3_8_3_b4_b2
            · exact ok_root_3_8_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9123)
            · exact ok_root_3_8_3_b4_b4
            · exact ok_root_3_8_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_3_8_3_b4_b6
            · exact ok_root_3_8_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9159)
            · exact ok_root_3_8_3_b4_b8
            · exact ok_root_3_8_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
            · exact ok_root_3_8_3_b4_b10
            · exact ok_root_3_8_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_3_8_3_b4_b12
            · exact ok_root_3_8_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9287)
            · exact ok_root_3_8_3_b4_b14
            · exact ok_root_3_8_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9314)
            · exact ok_root_3_8_3_b4_b16
            · exact ok_root_3_8_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9345)
            · exact ok_root_3_8_3_b4_b18
            · exact ok_root_3_8_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9376)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9376)
            · exact ok_root_3_8_3_b4_b20
            · exact ok_root_3_8_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9377)
            · exact ok_root_3_8_3_b4_b22
            · exact ok_root_3_8_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
            · exact ok_root_3_8_3_b4_b24
            · exact ok_root_3_8_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
            · exact ok_root_3_8_3_b4_b26
            · exact ok_root_3_8_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9479)
            · exact ok_root_3_8_3_b4_b28
            · exact ok_root_3_8_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
            · exact ok_root_3_8_3_b4_b30
            · exact ok_root_3_8_3_b4_b31

private theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.r T4_8.l T5_3.r suffix9528 = some suffix9544 := by decide +kernel

private theorem ok_root_3_8_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.r.l T5_3.l.l suffix9545 = some suffix9578 := by decide +kernel

private theorem ok_root_3_8_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.r.l T5_3.l.r suffix9578 = some suffix9611 := by decide +kernel

private theorem ok_root_3_8_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.r.r T5_3.l.l suffix9611 = some suffix9612 := by decide +kernel

private theorem ok_root_3_8_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.l T4_8.r.r T5_3.l.r suffix9612 = some suffix9639 := by decide +kernel

private theorem ok_root_3_8_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.r.l T5_3.l.l suffix9639 = some suffix9640 := by decide +kernel

private theorem ok_root_3_8_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.r.l T5_3.l.r suffix9640 = some suffix9641 := by decide +kernel

private theorem ok_root_3_8_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.r.r T5_3.l.l suffix9641 = some suffix9642 := by decide +kernel

private theorem ok_root_3_8_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.r.r T4_8.r.r T5_3.l.r suffix9642 = some suffix9643 := by decide +kernel

private theorem ok_root_3_8_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.r.l T5_3.l.l suffix9643 = some suffix9676 := by decide +kernel

private theorem ok_root_3_8_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.r.l T5_3.l.r suffix9676 = some suffix9709 := by decide +kernel

private theorem ok_root_3_8_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.r.r T5_3.l.l suffix9709 = some suffix9710 := by decide +kernel

private theorem ok_root_3_8_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.l T4_8.r.r T5_3.l.r suffix9710 = some suffix9743 := by decide +kernel

private theorem ok_root_3_8_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.r.l T5_3.l.l suffix9743 = some suffix9776 := by decide +kernel

private theorem ok_root_3_8_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.r.l T5_3.l.r suffix9776 = some suffix9809 := by decide +kernel

private theorem ok_root_3_8_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.r.r T5_3.l.l suffix9809 = some suffix9810 := by decide +kernel

private theorem ok_root_3_8_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.r.r T4_8.r.r T5_3.l.r suffix9810 = some suffix9841 := by decide +kernel

private theorem ok_root_3_8_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.r.l T5_3.l.l suffix9841 = some suffix9842 := by decide +kernel

private theorem ok_root_3_8_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.r.l T5_3.l.r suffix9842 = some suffix9870 := by decide +kernel

private theorem ok_root_3_8_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.r.r T5_3.l.l suffix9870 = some suffix9871 := by decide +kernel

private theorem ok_root_3_8_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.l T4_8.r.r T5_3.l.r suffix9871 = some suffix9872 := by decide +kernel

private theorem ok_root_3_8_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.r.l T5_3.l.l suffix9872 = some suffix9873 := by decide +kernel

private theorem ok_root_3_8_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.r.l T5_3.l.r suffix9873 = some suffix9874 := by decide +kernel

private theorem ok_root_3_8_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.r.r T5_3.l.l suffix9874 = some suffix9875 := by decide +kernel

private theorem ok_root_3_8_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.r.r T4_8.r.r T5_3.l.r suffix9875 = some suffix9876 := by decide +kernel

private theorem ok_root_3_8_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.r.l T5_3.l.l suffix9876 = some suffix9909 := by decide +kernel

private theorem ok_root_3_8_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.r.l T5_3.l.r suffix9909 = some suffix9942 := by decide +kernel

private theorem ok_root_3_8_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.r.r T5_3.l.l suffix9942 = some suffix9943 := by decide +kernel

private theorem ok_root_3_8_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.l T4_8.r.r T5_3.l.r suffix9943 = some suffix9974 := by decide +kernel

private theorem ok_root_3_8_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.r.l T5_3.l.l suffix9974 = some suffix10001 := by decide +kernel

private theorem ok_root_3_8_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.r.l T5_3.l.r suffix10001 = some suffix10033 := by decide +kernel

private theorem ok_root_3_8_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.r.r T5_3.l.l suffix10033 = some suffix10034 := by decide +kernel

private theorem ok_root_3_8_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.r.r T4_8.r.r T5_3.l.r suffix10034 = some suffix10058 := by decide +kernel

private theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.r T4_8.r T5_3.l suffix9544 = some suffix10058 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.r T4_8.r T5_3.l suffix9545 = some suffix10058
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9578)
            · exact ok_root_3_8_3_b6_b0
            · exact ok_root_3_8_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
            · exact ok_root_3_8_3_b6_b2
            · exact ok_root_3_8_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
            · exact ok_root_3_8_3_b6_b4
            · exact ok_root_3_8_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9642)
            · exact ok_root_3_8_3_b6_b6
            · exact ok_root_3_8_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9676)
            · exact ok_root_3_8_3_b6_b8
            · exact ok_root_3_8_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9710)
            · exact ok_root_3_8_3_b6_b10
            · exact ok_root_3_8_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
            · exact ok_root_3_8_3_b6_b12
            · exact ok_root_3_8_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
            · exact ok_root_3_8_3_b6_b14
            · exact ok_root_3_8_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9876)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
            · exact ok_root_3_8_3_b6_b16
            · exact ok_root_3_8_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9871)
            · exact ok_root_3_8_3_b6_b18
            · exact ok_root_3_8_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9873)
            · exact ok_root_3_8_3_b6_b20
            · exact ok_root_3_8_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9875)
            · exact ok_root_3_8_3_b6_b22
            · exact ok_root_3_8_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9974)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9909)
            · exact ok_root_3_8_3_b6_b24
            · exact ok_root_3_8_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
            · exact ok_root_3_8_3_b6_b26
            · exact ok_root_3_8_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_3_8_3_b6_b28
            · exact ok_root_3_8_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10034)
            · exact ok_root_3_8_3_b6_b30
            · exact ok_root_3_8_3_b6_b31

private theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.r T4_8.r T5_3.r suffix10058 = some suffix10280 := by decide +kernel

private theorem ok_root_3_8_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix10281 = some suffix10314 := by decide +kernel

private theorem ok_root_3_8_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix10314 = some suffix10315 := by decide +kernel

private theorem ok_root_3_8_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix10315 = some suffix10316 := by decide +kernel

private theorem ok_root_3_8_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix10316 = some suffix10317 := by decide +kernel

private theorem ok_root_3_8_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix10317 = some suffix10350 := by decide +kernel

private theorem ok_root_3_8_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix10350 = some suffix10381 := by decide +kernel

private theorem ok_root_3_8_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix10381 = some suffix10414 := by decide +kernel

private theorem ok_root_3_8_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix10414 = some suffix10447 := by decide +kernel

private theorem ok_root_3_8_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix10447 = some suffix10448 := by decide +kernel

private theorem ok_root_3_8_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix10448 = some suffix10449 := by decide +kernel

private theorem ok_root_3_8_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix10449 = some suffix10450 := by decide +kernel

private theorem ok_root_3_8_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix10450 = some suffix10451 := by decide +kernel

private theorem ok_root_3_8_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix10451 = some suffix10452 := by decide +kernel

private theorem ok_root_3_8_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix10452 = some suffix10453 := by decide +kernel

private theorem ok_root_3_8_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix10453 = some suffix10454 := by decide +kernel

private theorem ok_root_3_8_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix10454 = some suffix10455 := by decide +kernel

private theorem ok_root_3_8_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix10455 = some suffix10488 := by decide +kernel

private theorem ok_root_3_8_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix10488 = some suffix10489 := by decide +kernel

private theorem ok_root_3_8_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix10489 = some suffix10519 := by decide +kernel

private theorem ok_root_3_8_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix10519 = some suffix10520 := by decide +kernel

private theorem ok_root_3_8_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix10520 = some suffix10553 := by decide +kernel

private theorem ok_root_3_8_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix10553 = some suffix10585 := by decide +kernel

private theorem ok_root_3_8_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix10585 = some suffix10618 := by decide +kernel

private theorem ok_root_3_8_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix10618 = some suffix10651 := by decide +kernel

private theorem ok_root_3_8_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix10651 = some suffix10652 := by decide +kernel

private theorem ok_root_3_8_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix10652 = some suffix10653 := by decide +kernel

private theorem ok_root_3_8_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix10653 = some suffix10654 := by decide +kernel

private theorem ok_root_3_8_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix10654 = some suffix10655 := by decide +kernel

private theorem ok_root_3_8_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix10655 = some suffix10656 := by decide +kernel

private theorem ok_root_3_8_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix10656 = some suffix10657 := by decide +kernel

private theorem ok_root_3_8_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix10657 = some suffix10658 := by decide +kernel

private theorem ok_root_3_8_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix10658 = some suffix10659 := by decide +kernel

private theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.l T4_8.l T5_3.l suffix10280 = some suffix10659 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.l T4_8.l T5_3.l suffix10281 = some suffix10659
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10447)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10314)
            · exact ok_root_3_8_3_b8_b0
            · exact ok_root_3_8_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
            · exact ok_root_3_8_3_b8_b2
            · exact ok_root_3_8_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10350)
            · exact ok_root_3_8_3_b8_b4
            · exact ok_root_3_8_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10414)
            · exact ok_root_3_8_3_b8_b6
            · exact ok_root_3_8_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10448)
            · exact ok_root_3_8_3_b8_b8
            · exact ok_root_3_8_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
            · exact ok_root_3_8_3_b8_b10
            · exact ok_root_3_8_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10452)
            · exact ok_root_3_8_3_b8_b12
            · exact ok_root_3_8_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10454)
            · exact ok_root_3_8_3_b8_b14
            · exact ok_root_3_8_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
            · exact ok_root_3_8_3_b8_b16
            · exact ok_root_3_8_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10519)
            · exact ok_root_3_8_3_b8_b18
            · exact ok_root_3_8_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10553)
            · exact ok_root_3_8_3_b8_b20
            · exact ok_root_3_8_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10618)
            · exact ok_root_3_8_3_b8_b22
            · exact ok_root_3_8_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10652)
            · exact ok_root_3_8_3_b8_b24
            · exact ok_root_3_8_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10654)
            · exact ok_root_3_8_3_b8_b26
            · exact ok_root_3_8_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10656)
            · exact ok_root_3_8_3_b8_b28
            · exact ok_root_3_8_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10658)
            · exact ok_root_3_8_3_b8_b30
            · exact ok_root_3_8_3_b8_b31

private theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.l T4_8.l T5_3.r suffix10659 = some suffix10674 := by decide +kernel

private theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.l T4_8.r T5_3.l suffix10674 = some suffix10783 := by decide +kernel

private theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.l T4_8.r T5_3.r suffix10783 = some suffix10798 := by decide +kernel

private theorem ok_root_3_8_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.l suffix10799 = some suffix10832 := by decide +kernel

private theorem ok_root_3_8_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.r suffix10832 = some suffix10858 := by decide +kernel

private theorem ok_root_3_8_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.l suffix10858 = some suffix10891 := by decide +kernel

private theorem ok_root_3_8_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.r suffix10891 = some suffix10924 := by decide +kernel

private theorem ok_root_3_8_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.l suffix10924 = some suffix10925 := by decide +kernel

private theorem ok_root_3_8_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.r suffix10925 = some suffix10926 := by decide +kernel

private theorem ok_root_3_8_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.l suffix10926 = some suffix10959 := by decide +kernel

private theorem ok_root_3_8_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.r suffix10959 = some suffix10986 := by decide +kernel

private theorem ok_root_3_8_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.l suffix10986 = some suffix10987 := by decide +kernel

private theorem ok_root_3_8_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.r suffix10987 = some suffix10988 := by decide +kernel

private theorem ok_root_3_8_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.l suffix10988 = some suffix10989 := by decide +kernel

private theorem ok_root_3_8_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.r suffix10989 = some suffix10990 := by decide +kernel

private theorem ok_root_3_8_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.l suffix10990 = some suffix10991 := by decide +kernel

private theorem ok_root_3_8_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.r suffix10991 = some suffix10992 := by decide +kernel

private theorem ok_root_3_8_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.l suffix10992 = some suffix11007 := by decide +kernel

private theorem ok_root_3_8_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.r suffix11007 = some suffix11008 := by decide +kernel

private theorem ok_root_3_8_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.l suffix11008 = some suffix11041 := by decide +kernel

private theorem ok_root_3_8_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.r suffix11041 = some suffix11042 := by decide +kernel

private theorem ok_root_3_8_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.l suffix11042 = some suffix11075 := by decide +kernel

private theorem ok_root_3_8_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.r suffix11075 = some suffix11108 := by decide +kernel

private theorem ok_root_3_8_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.l suffix11108 = some suffix11131 := by decide +kernel

private theorem ok_root_3_8_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.r suffix11131 = some suffix11132 := by decide +kernel

private theorem ok_root_3_8_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.l suffix11132 = some suffix11165 := by decide +kernel

private theorem ok_root_3_8_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.r suffix11165 = some suffix11197 := by decide +kernel

private theorem ok_root_3_8_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.l suffix11197 = some suffix11224 := by decide +kernel

private theorem ok_root_3_8_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.r suffix11224 = some suffix11225 := by decide +kernel

private theorem ok_root_3_8_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.l suffix11225 = some suffix11258 := by decide +kernel

private theorem ok_root_3_8_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.r suffix11258 = some suffix11289 := by decide +kernel

private theorem ok_root_3_8_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.l suffix11289 = some suffix11299 := by decide +kernel

private theorem ok_root_3_8_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.r suffix11299 = some suffix11300 := by decide +kernel

private theorem ok_root_3_8_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.l suffix11300 = some suffix11331 := by decide +kernel

private theorem ok_root_3_8_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.r suffix11331 = some suffix11355 := by decide +kernel

private theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.r T4_8.l T5_3.l suffix10798 = some suffix11355 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.r T4_8.l T5_3.l suffix10799 = some suffix11355
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11008)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10986)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10832)
            · exact ok_root_3_8_3_b12_b0
            · exact ok_root_3_8_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10891)
            · exact ok_root_3_8_3_b12_b2
            · exact ok_root_3_8_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
            · exact ok_root_3_8_3_b12_b4
            · exact ok_root_3_8_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
            · exact ok_root_3_8_3_b12_b6
            · exact ok_root_3_8_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10987)
            · exact ok_root_3_8_3_b12_b8
            · exact ok_root_3_8_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10989)
            · exact ok_root_3_8_3_b12_b10
            · exact ok_root_3_8_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10991)
            · exact ok_root_3_8_3_b12_b12
            · exact ok_root_3_8_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11007)
            · exact ok_root_3_8_3_b12_b14
            · exact ok_root_3_8_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11041)
            · exact ok_root_3_8_3_b12_b16
            · exact ok_root_3_8_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
            · exact ok_root_3_8_3_b12_b18
            · exact ok_root_3_8_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_3_8_3_b12_b20
            · exact ok_root_3_8_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11165)
            · exact ok_root_3_8_3_b12_b22
            · exact ok_root_3_8_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11224)
            · exact ok_root_3_8_3_b12_b24
            · exact ok_root_3_8_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11258)
            · exact ok_root_3_8_3_b12_b26
            · exact ok_root_3_8_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11299)
            · exact ok_root_3_8_3_b12_b28
            · exact ok_root_3_8_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11331)
            · exact ok_root_3_8_3_b12_b30
            · exact ok_root_3_8_3_b12_b31

private theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.r T4_8.l T5_3.r suffix11355 = some suffix11370 := by decide +kernel

private theorem ok_root_3_8_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.r.l T5_3.l.l suffix11371 = some suffix11404 := by decide +kernel

private theorem ok_root_3_8_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.r.l T5_3.l.r suffix11404 = some suffix11437 := by decide +kernel

private theorem ok_root_3_8_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.r.r T5_3.l.l suffix11437 = some suffix11438 := by decide +kernel

private theorem ok_root_3_8_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.l T4_8.r.r T5_3.l.r suffix11438 = some suffix11455 := by decide +kernel

private theorem ok_root_3_8_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.r.l T5_3.l.l suffix11455 = some suffix11487 := by decide +kernel

private theorem ok_root_3_8_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.r.l T5_3.l.r suffix11487 = some suffix11520 := by decide +kernel

private theorem ok_root_3_8_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.r.r T5_3.l.l suffix11520 = some suffix11534 := by decide +kernel

private theorem ok_root_3_8_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.l T3_3.r.r T4_8.r.r T5_3.l.r suffix11534 = some suffix11564 := by decide +kernel

private theorem ok_root_3_8_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.r.l T5_3.l.l suffix11564 = some suffix11577 := by decide +kernel

private theorem ok_root_3_8_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.r.l T5_3.l.r suffix11577 = some suffix11578 := by decide +kernel

private theorem ok_root_3_8_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.r.r T5_3.l.l suffix11578 = some suffix11579 := by decide +kernel

private theorem ok_root_3_8_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.l T4_8.r.r T5_3.l.r suffix11579 = some suffix11580 := by decide +kernel

private theorem ok_root_3_8_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.r.l T5_3.l.l suffix11580 = some suffix11594 := by decide +kernel

private theorem ok_root_3_8_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.r.l T5_3.l.r suffix11594 = some suffix11595 := by decide +kernel

private theorem ok_root_3_8_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.r.r T5_3.l.l suffix11595 = some suffix11596 := by decide +kernel

private theorem ok_root_3_8_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.r.r T3_3.r.r T4_8.r.r T5_3.l.r suffix11596 = some suffix11597 := by decide +kernel

private theorem ok_root_3_8_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.r.l T5_3.l.l suffix11597 = some suffix11630 := by decide +kernel

private theorem ok_root_3_8_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.r.l T5_3.l.r suffix11630 = some suffix11663 := by decide +kernel

private theorem ok_root_3_8_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.r.r T5_3.l.l suffix11663 = some suffix11664 := by decide +kernel

private theorem ok_root_3_8_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.l T4_8.r.r T5_3.l.r suffix11664 = some suffix11688 := by decide +kernel

private theorem ok_root_3_8_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.r.l T5_3.l.l suffix11688 = some suffix11721 := by decide +kernel

private theorem ok_root_3_8_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.r.l T5_3.l.r suffix11721 = some suffix11754 := by decide +kernel

private theorem ok_root_3_8_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.r.r T5_3.l.l suffix11754 = some suffix11755 := by decide +kernel

private theorem ok_root_3_8_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.l T3_3.r.r T4_8.r.r T5_3.l.r suffix11755 = some suffix11788 := by decide +kernel

private theorem ok_root_3_8_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.r.l T5_3.l.l suffix11788 = some suffix11805 := by decide +kernel

private theorem ok_root_3_8_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.r.l T5_3.l.r suffix11805 = some suffix11829 := by decide +kernel

private theorem ok_root_3_8_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.r.r T5_3.l.l suffix11829 = some suffix11830 := by decide +kernel

private theorem ok_root_3_8_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.l T4_8.r.r T5_3.l.r suffix11830 = some suffix11831 := by decide +kernel

private theorem ok_root_3_8_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.r.l T5_3.l.l suffix11831 = some suffix11861 := by decide +kernel

private theorem ok_root_3_8_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.r.l T5_3.l.r suffix11861 = some suffix11894 := by decide +kernel

private theorem ok_root_3_8_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.r.r T5_3.l.l suffix11894 = some suffix11895 := by decide +kernel

private theorem ok_root_3_8_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.r.r T3_3.r.r T4_8.r.r T5_3.l.r suffix11895 = some suffix11914 := by decide +kernel

private theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_0.r T3_3.r T4_8.r T5_3.l suffix11370 = some suffix11914 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.r T3_3.r T4_8.r T5_3.l suffix11371 = some suffix11914
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11597)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11564)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11404)
            · exact ok_root_3_8_3_b14_b0
            · exact ok_root_3_8_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11438)
            · exact ok_root_3_8_3_b14_b2
            · exact ok_root_3_8_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11487)
            · exact ok_root_3_8_3_b14_b4
            · exact ok_root_3_8_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11534)
            · exact ok_root_3_8_3_b14_b6
            · exact ok_root_3_8_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11577)
            · exact ok_root_3_8_3_b14_b8
            · exact ok_root_3_8_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
            · exact ok_root_3_8_3_b14_b10
            · exact ok_root_3_8_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11594)
            · exact ok_root_3_8_3_b14_b12
            · exact ok_root_3_8_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11596)
            · exact ok_root_3_8_3_b14_b14
            · exact ok_root_3_8_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11688)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11630)
            · exact ok_root_3_8_3_b14_b16
            · exact ok_root_3_8_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
            · exact ok_root_3_8_3_b14_b18
            · exact ok_root_3_8_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11721)
            · exact ok_root_3_8_3_b14_b20
            · exact ok_root_3_8_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11755)
            · exact ok_root_3_8_3_b14_b22
            · exact ok_root_3_8_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11805)
            · exact ok_root_3_8_3_b14_b24
            · exact ok_root_3_8_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11830)
            · exact ok_root_3_8_3_b14_b26
            · exact ok_root_3_8_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11861)
            · exact ok_root_3_8_3_b14_b28
            · exact ok_root_3_8_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11895)
            · exact ok_root_3_8_3_b14_b30
            · exact ok_root_3_8_3_b14_b31

private theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_0.r T3_3.r T4_8.r T5_3.r suffix11914 = some suffix12011 := by decide +kernel

private theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.l T4_8.l T5_3.l suffix12011 = some suffix12101 := by decide +kernel

private theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.l T4_8.l T5_3.r suffix12101 = some suffix12102 := by decide +kernel

private theorem ok_root_3_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.l T4_8.r T5_3.l suffix12102 = some suffix12117 := by decide +kernel

private theorem ok_root_3_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.l T4_8.r T5_3.r suffix12117 = some suffix12118 := by decide +kernel

private theorem ok_root_3_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.r T4_8.l T5_3.l suffix12118 = some suffix12134 := by decide +kernel

private theorem ok_root_3_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.r T4_8.l T5_3.r suffix12134 = some suffix12135 := by decide +kernel

private theorem ok_root_3_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.l T3_3.r T4_8.r T5_3.l suffix12135 = some suffix12150 := by decide +kernel

private theorem ok_root_3_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.l T3_3.r T4_8.r T5_3.r suffix12150 = some suffix12161 := by decide +kernel

private theorem ok_root_3_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.l T4_8.l T5_3.l suffix12161 = some suffix12258 := by decide +kernel

private theorem ok_root_3_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.l T4_8.l T5_3.r suffix12258 = some suffix12259 := by decide +kernel

private theorem ok_root_3_8_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.l T4_8.r T5_3.l suffix12259 = some suffix12274 := by decide +kernel

private theorem ok_root_3_8_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.l T4_8.r T5_3.r suffix12274 = some suffix12275 := by decide +kernel

private theorem ok_root_3_8_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.l suffix12276 = some suffix12308 := by decide +kernel

private theorem ok_root_3_8_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.r suffix12308 = some suffix12309 := by decide +kernel

private theorem ok_root_3_8_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.l suffix12309 = some suffix12342 := by decide +kernel

private theorem ok_root_3_8_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.r suffix12342 = some suffix12375 := by decide +kernel

private theorem ok_root_3_8_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.l suffix12375 = some suffix12376 := by decide +kernel

private theorem ok_root_3_8_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.r suffix12376 = some suffix12377 := by decide +kernel

private theorem ok_root_3_8_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.l suffix12377 = some suffix12399 := by decide +kernel

private theorem ok_root_3_8_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.r suffix12399 = some suffix12420 := by decide +kernel

private theorem ok_root_3_8_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.l suffix12420 = some suffix12437 := by decide +kernel

private theorem ok_root_3_8_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.r suffix12437 = some suffix12438 := by decide +kernel

private theorem ok_root_3_8_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.l suffix12438 = some suffix12471 := by decide +kernel

private theorem ok_root_3_8_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.r suffix12471 = some suffix12500 := by decide +kernel

private theorem ok_root_3_8_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.l suffix12500 = some suffix12501 := by decide +kernel

private theorem ok_root_3_8_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.r suffix12501 = some suffix12502 := by decide +kernel

private theorem ok_root_3_8_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.l T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.l suffix12502 = some suffix12528 := by decide +kernel

private theorem ok_root_3_8_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.l T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.r suffix12528 = some suffix12548 := by decide +kernel

private theorem ok_root_3_8_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.l suffix12548 = some suffix12549 := by decide +kernel

private theorem ok_root_3_8_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.l T3_3.r.l T4_8.l.l T5_3.l.r suffix12549 = some suffix12550 := by decide +kernel

private theorem ok_root_3_8_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.l suffix12550 = some suffix12551 := by decide +kernel

private theorem ok_root_3_8_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.l T3_3.r.l T4_8.l.r T5_3.l.r suffix12551 = some suffix12552 := by decide +kernel

private theorem ok_root_3_8_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.l suffix12552 = some suffix12553 := by decide +kernel

private theorem ok_root_3_8_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.l T3_3.r.r T4_8.l.l T5_3.l.r suffix12553 = some suffix12553 := by decide +kernel

private theorem ok_root_3_8_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.l suffix12553 = some suffix12554 := by decide +kernel

private theorem ok_root_3_8_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.l T3_3.r.r T4_8.l.r T5_3.l.r suffix12554 = some suffix12555 := by decide +kernel

private theorem ok_root_3_8_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.l suffix12555 = some suffix12556 := by decide +kernel

private theorem ok_root_3_8_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.r T3_3.r.l T4_8.l.l T5_3.l.r suffix12556 = some suffix12557 := by decide +kernel

private theorem ok_root_3_8_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.l suffix12557 = some suffix12558 := by decide +kernel

private theorem ok_root_3_8_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.r T3_3.r.l T4_8.l.r T5_3.l.r suffix12558 = some suffix12559 := by decide +kernel

private theorem ok_root_3_8_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.l suffix12559 = some suffix12560 := by decide +kernel

private theorem ok_root_3_8_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.r T3_3.r.r T4_8.l.l T5_3.l.r suffix12560 = some suffix12561 := by decide +kernel

private theorem ok_root_3_8_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.r.r T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.l suffix12561 = some suffix12562 := by decide +kernel

private theorem ok_root_3_8_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.r.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.r.r T2_0.r.r T3_3.r.r T4_8.l.r T5_3.l.r suffix12562 = some suffix12563 := by decide +kernel

private theorem ok_root_3_8_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_3.l suffix12275 = some suffix12563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.r T2_0.r T3_3.r T4_8.l T5_3.l suffix12276 = some suffix12563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12420)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12308)
            · exact ok_root_3_8_3_b28_b0
            · exact ok_root_3_8_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12342)
            · exact ok_root_3_8_3_b28_b2
            · exact ok_root_3_8_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
            · exact ok_root_3_8_3_b28_b4
            · exact ok_root_3_8_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12399)
            · exact ok_root_3_8_3_b28_b6
            · exact ok_root_3_8_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12437)
            · exact ok_root_3_8_3_b28_b8
            · exact ok_root_3_8_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12471)
            · exact ok_root_3_8_3_b28_b10
            · exact ok_root_3_8_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12501)
            · exact ok_root_3_8_3_b28_b12
            · exact ok_root_3_8_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12528)
            · exact ok_root_3_8_3_b28_b14
            · exact ok_root_3_8_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12549)
            · exact ok_root_3_8_3_b28_b16
            · exact ok_root_3_8_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12551)
            · exact ok_root_3_8_3_b28_b18
            · exact ok_root_3_8_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12553)
            · exact ok_root_3_8_3_b28_b20
            · exact ok_root_3_8_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12554)
            · exact ok_root_3_8_3_b28_b22
            · exact ok_root_3_8_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12556)
            · exact ok_root_3_8_3_b28_b24
            · exact ok_root_3_8_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12558)
            · exact ok_root_3_8_3_b28_b26
            · exact ok_root_3_8_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12560)
            · exact ok_root_3_8_3_b28_b28
            · exact ok_root_3_8_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12562)
            · exact ok_root_3_8_3_b28_b30
            · exact ok_root_3_8_3_b28_b31

private theorem ok_root_3_8_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_3.r suffix12563 = some suffix12574 := by decide +kernel

private theorem ok_root_3_8_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_3.l suffix12574 = some suffix12814 := by decide +kernel

private theorem ok_root_3_8_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_3.r suffix12814 = some suffix12841 := by decide +kernel

private theorem ok_root_3_8_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_3.v) T1_11 T2_0 T3_3 T4_8 T5_3 suffix7651 = some suffix12841 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_3 T4_8 T5_3 suffix7652 = some suffix12841
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12011)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8549)
            · exact ok_root_3_8_3_b0
            · exact ok_root_3_8_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8925)
            · exact ok_root_3_8_3_b2
            · exact ok_root_3_8_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9528)
            · exact ok_root_3_8_3_b4
            · exact ok_root_3_8_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10058)
            · exact ok_root_3_8_3_b6
            · exact ok_root_3_8_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10659)
            · exact ok_root_3_8_3_b8
            · exact ok_root_3_8_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10783)
            · exact ok_root_3_8_3_b10
            · exact ok_root_3_8_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11355)
            · exact ok_root_3_8_3_b12
            · exact ok_root_3_8_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11914)
            · exact ok_root_3_8_3_b14
            · exact ok_root_3_8_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12118)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12101)
            · exact ok_root_3_8_3_b16
            · exact ok_root_3_8_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12117)
            · exact ok_root_3_8_3_b18
            · exact ok_root_3_8_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12134)
            · exact ok_root_3_8_3_b20
            · exact ok_root_3_8_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12150)
            · exact ok_root_3_8_3_b22
            · exact ok_root_3_8_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12258)
            · exact ok_root_3_8_3_b24
            · exact ok_root_3_8_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12274)
            · exact ok_root_3_8_3_b26
            · exact ok_root_3_8_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12563)
            · exact ok_root_3_8_3_b28
            · exact ok_root_3_8_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12814)
            · exact ok_root_3_8_3_b30
            · exact ok_root_3_8_3_b31

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix12841 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_10 : run_root_3_8 T5_10 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8_11 : run_root_3_8 T5_11 suffix12851 = some suffix12851 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix5275 = some suffix12851 := by
  have h12 : allH [] run_root_3_8 suffix12851 = some suffix12851 := rfl
  have h11 := prepend (f := run_root_3_8) ok_root_3_8_11 h12
  have h10 := prepend (f := run_root_3_8) ok_root_3_8_10 h11
  have h9 := prepend (f := run_root_3_8) ok_root_3_8_9 h10
  have h8 := prepend (f := run_root_3_8) ok_root_3_8_8 h9
  have h7 := prepend (f := run_root_3_8) ok_root_3_8_7 h8
  have h6 := prepend (f := run_root_3_8) ok_root_3_8_6 h7
  have h5 := prepend (f := run_root_3_8) ok_root_3_8_5 h6
  have h4 := prepend (f := run_root_3_8) ok_root_3_8_4 h5
  have h3 := prepend (f := run_root_3_8) ok_root_3_8_3 h4
  have h2 := prepend (f := run_root_3_8) ok_root_3_8_2 h3
  have h1 := prepend (f := run_root_3_8) ok_root_3_8_1 h2
  have h0 := prepend (f := run_root_3_8) ok_root_3_8_0 h1
  exact h0

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12851 = some suffix12945 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12945 = some suffix12947 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12947 = some suffix12947 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2751 = some suffix12947 := by
  have h12 : allH [] run_root_3 suffix12947 = some suffix12947 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12947 = some suffix13169 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix13169 = some suffix13193 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix13193 = some suffix13206 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix13206 = some suffix13217 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix13217 = some suffix13224 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix13224 = some suffix13239 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix13239 = some suffix13276 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix13276 = some suffix13289 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_0.v) T1_11 T2_0 L3 L4 L5 suffix0 = some suffix13289 := by
  have h12 : allH [] run_root suffix13289 = some suffix13289 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_0 L3 L4 L5 hs_11_0 = true := by
  rw [Replay11_00.original]
  exact Replay11_00.checked
#print axioms sub2_11_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
