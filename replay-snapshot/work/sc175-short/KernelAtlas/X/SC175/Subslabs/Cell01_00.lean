import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_0.v).add v.v) T1_1 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix93 = some suffix147 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add v.v) T1_1 T2_0 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix147 = some suffix149 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix149 = some suffix151 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix151 = some suffix167 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_0 T3_8 T4_3 v

private theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix167 = some suffix167 := by decide +kernel

private theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix167 = some suffix167 := by decide +kernel

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix167 = some suffix167 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix167 = some suffix167 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix167 = some suffix168 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix168 = some suffix169 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix169 = some suffix170 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix170 = some suffix176 := by decide +kernel

private theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.l suffix177 = some suffix188 := by decide +kernel

private theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.r suffix188 = some suffix230 := by decide +kernel

private theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.l suffix230 = some suffix232 := by decide +kernel

private theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.r suffix232 = some suffix269 := by decide +kernel

private theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.l suffix269 = some suffix354 := by decide +kernel

private theorem ok_root_8_3_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l suffix355 = some suffix356 := by decide +kernel

private theorem ok_root_8_3_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r suffix356 = some suffix357 := by decide +kernel

private theorem ok_root_8_3_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l suffix357 = some suffix390 := by decide +kernel

private theorem ok_root_8_3_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r suffix390 = some suffix423 := by decide +kernel

private theorem ok_root_8_3_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l suffix423 = some suffix424 := by decide +kernel

private theorem ok_root_8_3_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r suffix424 = some suffix425 := by decide +kernel

private theorem ok_root_8_3_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l suffix425 = some suffix458 := by decide +kernel

private theorem ok_root_8_3_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r suffix458 = some suffix491 := by decide +kernel

private theorem ok_root_8_3_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l suffix491 = some suffix492 := by decide +kernel

private theorem ok_root_8_3_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r suffix492 = some suffix493 := by decide +kernel

private theorem ok_root_8_3_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l suffix493 = some suffix510 := by decide +kernel

private theorem ok_root_8_3_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r suffix510 = some suffix511 := by decide +kernel

private theorem ok_root_8_3_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l suffix511 = some suffix512 := by decide +kernel

private theorem ok_root_8_3_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r suffix512 = some suffix513 := by decide +kernel

private theorem ok_root_8_3_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l suffix513 = some suffix538 := by decide +kernel

private theorem ok_root_8_3_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r suffix538 = some suffix539 := by decide +kernel

private theorem ok_root_8_3_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l suffix539 = some suffix540 := by decide +kernel

private theorem ok_root_8_3_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r suffix540 = some suffix541 := by decide +kernel

private theorem ok_root_8_3_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l suffix541 = some suffix570 := by decide +kernel

private theorem ok_root_8_3_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r suffix570 = some suffix594 := by decide +kernel

private theorem ok_root_8_3_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_8_3_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_8_3_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l suffix596 = some suffix623 := by decide +kernel

private theorem ok_root_8_3_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r suffix623 = some suffix646 := by decide +kernel

private theorem ok_root_8_3_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l suffix646 = some suffix647 := by decide +kernel

private theorem ok_root_8_3_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r suffix647 = some suffix647 := by decide +kernel

private theorem ok_root_8_3_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l suffix647 = some suffix648 := by decide +kernel

private theorem ok_root_8_3_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r suffix648 = some suffix649 := by decide +kernel

private theorem ok_root_8_3_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l suffix649 = some suffix650 := by decide +kernel

private theorem ok_root_8_3_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r suffix650 = some suffix650 := by decide +kernel

private theorem ok_root_8_3_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l suffix650 = some suffix669 := by decide +kernel

private theorem ok_root_8_3_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r suffix669 = some suffix670 := by decide +kernel

private theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.r suffix354 = some suffix670 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.r suffix355 = some suffix670
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_8_3_8_b5_b0
            · exact ok_root_8_3_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
            · exact ok_root_8_3_8_b5_b2
            · exact ok_root_8_3_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_8_3_8_b5_b4
            · exact ok_root_8_3_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_8_3_8_b5_b6
            · exact ok_root_8_3_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_8_3_8_b5_b8
            · exact ok_root_8_3_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_8_3_8_b5_b10
            · exact ok_root_8_3_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_8_3_8_b5_b12
            · exact ok_root_8_3_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_8_3_8_b5_b14
            · exact ok_root_8_3_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_8_3_8_b5_b16
            · exact ok_root_8_3_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_8_3_8_b5_b18
            · exact ok_root_8_3_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_8_3_8_b5_b20
            · exact ok_root_8_3_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_8_3_8_b5_b22
            · exact ok_root_8_3_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_3_8_b5_b24
            · exact ok_root_8_3_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_8_3_8_b5_b26
            · exact ok_root_8_3_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_8_3_8_b5_b28
            · exact ok_root_8_3_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_3_8_b5_b30
            · exact ok_root_8_3_8_b5_b31

private theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.l suffix670 = some suffix747 := by decide +kernel

private theorem ok_root_8_3_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix748 = some suffix781 := by decide +kernel

private theorem ok_root_8_3_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix781 = some suffix814 := by decide +kernel

private theorem ok_root_8_3_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix814 = some suffix843 := by decide +kernel

private theorem ok_root_8_3_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix843 = some suffix876 := by decide +kernel

private theorem ok_root_8_3_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix876 = some suffix909 := by decide +kernel

private theorem ok_root_8_3_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix909 = some suffix942 := by decide +kernel

private theorem ok_root_8_3_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix942 = some suffix975 := by decide +kernel

private theorem ok_root_8_3_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix975 = some suffix1008 := by decide +kernel

private theorem ok_root_8_3_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1008 = some suffix1033 := by decide +kernel

private theorem ok_root_8_3_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1033 = some suffix1058 := by decide +kernel

private theorem ok_root_8_3_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix1058 = some suffix1059 := by decide +kernel

private theorem ok_root_8_3_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix1059 = some suffix1084 := by decide +kernel

private theorem ok_root_8_3_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix1084 = some suffix1117 := by decide +kernel

private theorem ok_root_8_3_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix1117 = some suffix1150 := by decide +kernel

private theorem ok_root_8_3_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix1150 = some suffix1183 := by decide +kernel

private theorem ok_root_8_3_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix1183 = some suffix1216 := by decide +kernel

private theorem ok_root_8_3_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix1216 = some suffix1247 := by decide +kernel

private theorem ok_root_8_3_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix1247 = some suffix1280 := by decide +kernel

private theorem ok_root_8_3_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix1280 = some suffix1291 := by decide +kernel

private theorem ok_root_8_3_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix1291 = some suffix1322 := by decide +kernel

private theorem ok_root_8_3_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix1322 = some suffix1355 := by decide +kernel

private theorem ok_root_8_3_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix1355 = some suffix1388 := by decide +kernel

private theorem ok_root_8_3_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix1388 = some suffix1419 := by decide +kernel

private theorem ok_root_8_3_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix1419 = some suffix1452 := by decide +kernel

private theorem ok_root_8_3_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1452 = some suffix1469 := by decide +kernel

private theorem ok_root_8_3_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1469 = some suffix1492 := by decide +kernel

private theorem ok_root_8_3_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix1492 = some suffix1497 := by decide +kernel

private theorem ok_root_8_3_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix1497 = some suffix1518 := by decide +kernel

private theorem ok_root_8_3_8_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix1518 = some suffix1551 := by decide +kernel

private theorem ok_root_8_3_8_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix1551 = some suffix1584 := by decide +kernel

private theorem ok_root_8_3_8_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix1584 = some suffix1613 := by decide +kernel

private theorem ok_root_8_3_8_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix1613 = some suffix1646 := by decide +kernel

private theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.r suffix747 = some suffix1646 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.r suffix748 = some suffix1646
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
            · exact ok_root_8_3_8_b7_b0
            · exact ok_root_8_3_8_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_8_3_8_b7_b2
            · exact ok_root_8_3_8_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
            · exact ok_root_8_3_8_b7_b4
            · exact ok_root_8_3_8_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix975)
            · exact ok_root_8_3_8_b7_b6
            · exact ok_root_8_3_8_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
            · exact ok_root_8_3_8_b7_b8
            · exact ok_root_8_3_8_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
            · exact ok_root_8_3_8_b7_b10
            · exact ok_root_8_3_8_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
            · exact ok_root_8_3_8_b7_b12
            · exact ok_root_8_3_8_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
            · exact ok_root_8_3_8_b7_b14
            · exact ok_root_8_3_8_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_8_3_8_b7_b16
            · exact ok_root_8_3_8_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_3_8_b7_b18
            · exact ok_root_8_3_8_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_8_3_8_b7_b20
            · exact ok_root_8_3_8_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
            · exact ok_root_8_3_8_b7_b22
            · exact ok_root_8_3_8_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
            · exact ok_root_8_3_8_b7_b24
            · exact ok_root_8_3_8_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1497)
            · exact ok_root_8_3_8_b7_b26
            · exact ok_root_8_3_8_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1551)
            · exact ok_root_8_3_8_b7_b28
            · exact ok_root_8_3_8_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1613)
            · exact ok_root_8_3_8_b7_b30
            · exact ok_root_8_3_8_b7_b31

private theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.l suffix1646 = some suffix1647 := by decide +kernel

private theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_8.r suffix1647 = some suffix1648 := by decide +kernel

private theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.l suffix1648 = some suffix1648 := by decide +kernel

private theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_8.r suffix1648 = some suffix1649 := by decide +kernel

private theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.l suffix1649 = some suffix1652 := by decide +kernel

private theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_8.r suffix1652 = some suffix1661 := by decide +kernel

private theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.l suffix1661 = some suffix1666 := by decide +kernel

private theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_8.r suffix1666 = some suffix1790 := by decide +kernel

private theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.l suffix1790 = some suffix1791 := by decide +kernel

private theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_8.r suffix1791 = some suffix1792 := by decide +kernel

private theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.l suffix1792 = some suffix1792 := by decide +kernel

private theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_8.r suffix1792 = some suffix1793 := by decide +kernel

private theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.l suffix1793 = some suffix1794 := by decide +kernel

private theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_8.r suffix1794 = some suffix1803 := by decide +kernel

private theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.l suffix1803 = some suffix1809 := by decide +kernel

private theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_8.r suffix1809 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.l suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_8.r suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.l suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_8.r suffix1933 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.l suffix1933 = some suffix1934 := by decide +kernel

private theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_8.r suffix1934 = some suffix1935 := by decide +kernel

private theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.l suffix1935 = some suffix1936 := by decide +kernel

private theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_8.r suffix1936 = some suffix1942 := by decide +kernel

private theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_1 T2_0 T3_8 T4_3 T5_8 suffix176 = some suffix1942 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_8 T4_3 T5_8 suffix177 = some suffix1942
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix232)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1647)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1648)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1652)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1792)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1794)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1809)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1934)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

private theorem ok_root_8_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.l suffix1943 = some suffix1944 := by decide +kernel

private theorem ok_root_8_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_9.r suffix1944 = some suffix1944 := by decide +kernel

private theorem ok_root_8_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.l suffix1944 = some suffix1956 := by decide +kernel

private theorem ok_root_8_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_9.r suffix1956 = some suffix1957 := by decide +kernel

private theorem ok_root_8_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.l suffix1957 = some suffix1969 := by decide +kernel

private theorem ok_root_8_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_9.r suffix1969 = some suffix1970 := by decide +kernel

private theorem ok_root_8_3_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix1971 = some suffix2004 := by decide +kernel

private theorem ok_root_8_3_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2004 = some suffix2005 := by decide +kernel

private theorem ok_root_8_3_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2005 = some suffix2038 := by decide +kernel

private theorem ok_root_8_3_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2038 = some suffix2039 := by decide +kernel

private theorem ok_root_8_3_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix2039 = some suffix2072 := by decide +kernel

private theorem ok_root_8_3_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix2072 = some suffix2073 := by decide +kernel

private theorem ok_root_8_3_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix2073 = some suffix2106 := by decide +kernel

private theorem ok_root_8_3_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix2106 = some suffix2139 := by decide +kernel

private theorem ok_root_8_3_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix2139 = some suffix2140 := by decide +kernel

private theorem ok_root_8_3_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix2140 = some suffix2141 := by decide +kernel

private theorem ok_root_8_3_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix2141 = some suffix2142 := by decide +kernel

private theorem ok_root_8_3_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.r suffix2142 = some suffix2143 := by decide +kernel

private theorem ok_root_8_3_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.l suffix2143 = some suffix2144 := by decide +kernel

private theorem ok_root_8_3_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.r suffix2144 = some suffix2145 := by decide +kernel

private theorem ok_root_8_3_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.l suffix2145 = some suffix2178 := by decide +kernel

private theorem ok_root_8_3_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.r suffix2178 = some suffix2179 := by decide +kernel

private theorem ok_root_8_3_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.l suffix2179 = some suffix2180 := by decide +kernel

private theorem ok_root_8_3_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_9.l.r suffix2180 = some suffix2181 := by decide +kernel

private theorem ok_root_8_3_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.l suffix2181 = some suffix2212 := by decide +kernel

private theorem ok_root_8_3_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_9.l.r suffix2212 = some suffix2213 := by decide +kernel

private theorem ok_root_8_3_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.l suffix2213 = some suffix2245 := by decide +kernel

private theorem ok_root_8_3_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_9.l.r suffix2245 = some suffix2246 := by decide +kernel

private theorem ok_root_8_3_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.l suffix2246 = some suffix2279 := by decide +kernel

private theorem ok_root_8_3_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.r T5_9.l.r suffix2279 = some suffix2280 := by decide +kernel

private theorem ok_root_8_3_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.l suffix2280 = some suffix2281 := by decide +kernel

private theorem ok_root_8_3_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.l T5_9.l.r suffix2281 = some suffix2282 := by decide +kernel

private theorem ok_root_8_3_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.l suffix2282 = some suffix2283 := by decide +kernel

private theorem ok_root_8_3_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.r.r T5_9.l.r suffix2283 = some suffix2284 := by decide +kernel

private theorem ok_root_8_3_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.l suffix2284 = some suffix2285 := by decide +kernel

private theorem ok_root_8_3_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.l T5_9.l.r suffix2285 = some suffix2286 := by decide +kernel

private theorem ok_root_8_3_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.l suffix2286 = some suffix2319 := by decide +kernel

private theorem ok_root_8_3_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.r.r T5_9.l.r suffix2319 = some suffix2320 := by decide +kernel

private theorem ok_root_8_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_9.l suffix1970 = some suffix2320 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_3.r T5_9.l suffix1971 = some suffix2320
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
            · exact ok_root_8_3_9_b6_b0
            · exact ok_root_8_3_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
            · exact ok_root_8_3_9_b6_b2
            · exact ok_root_8_3_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2072)
            · exact ok_root_8_3_9_b6_b4
            · exact ok_root_8_3_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_8_3_9_b6_b6
            · exact ok_root_8_3_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
            · exact ok_root_8_3_9_b6_b8
            · exact ok_root_8_3_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2142)
            · exact ok_root_8_3_9_b6_b10
            · exact ok_root_8_3_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
            · exact ok_root_8_3_9_b6_b12
            · exact ok_root_8_3_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_3_9_b6_b14
            · exact ok_root_8_3_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_8_3_9_b6_b16
            · exact ok_root_8_3_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
            · exact ok_root_8_3_9_b6_b18
            · exact ok_root_8_3_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_8_3_9_b6_b20
            · exact ok_root_8_3_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_8_3_9_b6_b22
            · exact ok_root_8_3_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_8_3_9_b6_b24
            · exact ok_root_8_3_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2283)
            · exact ok_root_8_3_9_b6_b26
            · exact ok_root_8_3_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_8_3_9_b6_b28
            · exact ok_root_8_3_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_8_3_9_b6_b30
            · exact ok_root_8_3_9_b6_b31

private theorem ok_root_8_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_9.r suffix2320 = some suffix2328 := by decide +kernel

private theorem ok_root_8_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_9.l suffix2328 = some suffix2328 := by decide +kernel

private theorem ok_root_8_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_3.l T5_9.r suffix2328 = some suffix2328 := by decide +kernel

private theorem ok_root_8_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_9.l suffix2328 = some suffix2329 := by decide +kernel

private theorem ok_root_8_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_3.r T5_9.r suffix2329 = some suffix2329 := by decide +kernel

private theorem ok_root_8_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_9.l suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_8_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_3.l T5_9.r suffix2330 = some suffix2330 := by decide +kernel

private theorem ok_root_8_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_9.l suffix2330 = some suffix2344 := by decide +kernel

private theorem ok_root_8_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_3.r T5_9.r suffix2344 = some suffix2345 := by decide +kernel

private theorem ok_root_8_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_9.l suffix2345 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_3.l T5_9.r suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_9.l suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_8_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_3.r T5_9.r suffix2347 = some suffix2347 := by decide +kernel

private theorem ok_root_8_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_9.l suffix2347 = some suffix2348 := by decide +kernel

private theorem ok_root_8_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_3.l T5_9.r suffix2348 = some suffix2348 := by decide +kernel

private theorem ok_root_8_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_9.l suffix2348 = some suffix2364 := by decide +kernel

private theorem ok_root_8_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_3.r T5_9.r suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_9.l suffix2365 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_3.l T5_9.r suffix2365 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_9.l suffix2365 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_3.r T5_9.r suffix2365 = some suffix2365 := by decide +kernel

private theorem ok_root_8_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_9.l suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_8_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_3.l T5_9.r suffix2366 = some suffix2366 := by decide +kernel

private theorem ok_root_8_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_9.l suffix2366 = some suffix2370 := by decide +kernel

private theorem ok_root_8_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_3.r T5_9.r suffix2370 = some suffix2371 := by decide +kernel

private theorem ok_root_8_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_3.v).add T5_9.v) T1_1 T2_0 T3_8 T4_3 T5_9 suffix1942 = some suffix2371 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_8 T4_3 T5_9 suffix1943 = some suffix2371
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1944)
            · exact ok_root_8_3_9_b0
            · exact ok_root_8_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
            · exact ok_root_8_3_9_b2
            · exact ok_root_8_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_8_3_9_b4
            · exact ok_root_8_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
            · exact ok_root_8_3_9_b6
            · exact ok_root_8_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_3_9_b8
            · exact ok_root_8_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
            · exact ok_root_8_3_9_b10
            · exact ok_root_8_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_8_3_9_b12
            · exact ok_root_8_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2344)
            · exact ok_root_8_3_9_b14
            · exact ok_root_8_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_3_9_b16
            · exact ok_root_8_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_8_3_9_b18
            · exact ok_root_8_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_8_3_9_b20
            · exact ok_root_8_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_8_3_9_b22
            · exact ok_root_8_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_8_3_9_b24
            · exact ok_root_8_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_8_3_9_b26
            · exact ok_root_8_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_8_3_9_b28
            · exact ok_root_8_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2370)
            · exact ok_root_8_3_9_b30
            · exact ok_root_8_3_9_b31

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2371 = some suffix2372 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix167 = some suffix2372 := by
  have h12 : allH [] run_root_8_3 suffix2372 = some suffix2372 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

private noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_0 T3_8 T4_4 v

private theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_1 : run_root_8_4 T5_1 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix2372 = some suffix2372 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix2372 = some suffix2373 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix2373 = some suffix2588 := by decide +kernel

private theorem ok_root_8_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_4.l T5_9.l suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_8_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_4.l T5_9.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.l T4_4.r T5_9.l suffix2591 = some suffix2591 := by decide +kernel

private theorem ok_root_8_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.l T4_4.r T5_9.r suffix2591 = some suffix2591 := by decide +kernel

private theorem ok_root_8_4_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_4.l.l T5_9.l.l suffix2592 = some suffix2624 := by decide +kernel

private theorem ok_root_8_4_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_4.l.l T5_9.l.r suffix2624 = some suffix2625 := by decide +kernel

private theorem ok_root_8_4_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_4.l.r T5_9.l.l suffix2625 = some suffix2626 := by decide +kernel

private theorem ok_root_8_4_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_4.l.r T5_9.l.r suffix2626 = some suffix2627 := by decide +kernel

private theorem ok_root_8_4_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_4.l.l T5_9.l.l suffix2627 = some suffix2660 := by decide +kernel

private theorem ok_root_8_4_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_4.l.l T5_9.l.r suffix2660 = some suffix2693 := by decide +kernel

private theorem ok_root_8_4_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_4.l.r T5_9.l.l suffix2693 = some suffix2726 := by decide +kernel

private theorem ok_root_8_4_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_4.l.r T5_9.l.r suffix2726 = some suffix2759 := by decide +kernel

private theorem ok_root_8_4_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_4.l.l T5_9.l.l suffix2759 = some suffix2760 := by decide +kernel

private theorem ok_root_8_4_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_4.l.l T5_9.l.r suffix2760 = some suffix2761 := by decide +kernel

private theorem ok_root_8_4_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_4.l.r T5_9.l.l suffix2761 = some suffix2762 := by decide +kernel

private theorem ok_root_8_4_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_4.l.r T5_9.l.r suffix2762 = some suffix2763 := by decide +kernel

private theorem ok_root_8_4_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.l suffix2763 = some suffix2796 := by decide +kernel

private theorem ok_root_8_4_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.r suffix2796 = some suffix2797 := by decide +kernel

private theorem ok_root_8_4_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.l suffix2797 = some suffix2798 := by decide +kernel

private theorem ok_root_8_4_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.r suffix2798 = some suffix2799 := by decide +kernel

private theorem ok_root_8_4_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_4.l.l T5_9.l.l suffix2799 = some suffix2800 := by decide +kernel

private theorem ok_root_8_4_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_4.l.l T5_9.l.r suffix2800 = some suffix2801 := by decide +kernel

private theorem ok_root_8_4_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_4.l.r T5_9.l.l suffix2801 = some suffix2802 := by decide +kernel

private theorem ok_root_8_4_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_4.l.r T5_9.l.r suffix2802 = some suffix2803 := by decide +kernel

private theorem ok_root_8_4_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_4.l.l T5_9.l.l suffix2803 = some suffix2836 := by decide +kernel

private theorem ok_root_8_4_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_4.l.l T5_9.l.r suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_8_4_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_4.l.r T5_9.l.l suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_8_4_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_4.l.r T5_9.l.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_8_4_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_4.l.l T5_9.l.l suffix2839 = some suffix2840 := by decide +kernel

private theorem ok_root_8_4_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_4.l.l T5_9.l.r suffix2840 = some suffix2841 := by decide +kernel

private theorem ok_root_8_4_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_4.l.r T5_9.l.l suffix2841 = some suffix2842 := by decide +kernel

private theorem ok_root_8_4_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_4.l.r T5_9.l.r suffix2842 = some suffix2842 := by decide +kernel

private theorem ok_root_8_4_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.l suffix2842 = some suffix2875 := by decide +kernel

private theorem ok_root_8_4_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.l T5_9.l.r suffix2875 = some suffix2876 := by decide +kernel

private theorem ok_root_8_4_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.l suffix2876 = some suffix2877 := by decide +kernel

private theorem ok_root_8_4_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_4.l.r T5_9.l.r suffix2877 = some suffix2878 := by decide +kernel

private theorem ok_root_8_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.l suffix2591 = some suffix2878 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.l suffix2592 = some suffix2878
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2624)
            · exact ok_root_8_4_9_b4_b0
            · exact ok_root_8_4_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2626)
            · exact ok_root_8_4_9_b4_b2
            · exact ok_root_8_4_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2660)
            · exact ok_root_8_4_9_b4_b4
            · exact ok_root_8_4_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
            · exact ok_root_8_4_9_b4_b6
            · exact ok_root_8_4_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2760)
            · exact ok_root_8_4_9_b4_b8
            · exact ok_root_8_4_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2762)
            · exact ok_root_8_4_9_b4_b10
            · exact ok_root_8_4_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_8_4_9_b4_b12
            · exact ok_root_8_4_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_8_4_9_b4_b14
            · exact ok_root_8_4_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2800)
            · exact ok_root_8_4_9_b4_b16
            · exact ok_root_8_4_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_8_4_9_b4_b18
            · exact ok_root_8_4_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_8_4_9_b4_b20
            · exact ok_root_8_4_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_8_4_9_b4_b22
            · exact ok_root_8_4_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2840)
            · exact ok_root_8_4_9_b4_b24
            · exact ok_root_8_4_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2842)
            · exact ok_root_8_4_9_b4_b26
            · exact ok_root_8_4_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_8_4_9_b4_b28
            · exact ok_root_8_4_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2877)
            · exact ok_root_8_4_9_b4_b30
            · exact ok_root_8_4_9_b4_b31

private theorem ok_root_8_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.l T5_9.r suffix2878 = some suffix2892 := by decide +kernel

private theorem ok_root_8_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.l suffix2892 = some suffix2902 := by decide +kernel

private theorem ok_root_8_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_8.r T4_4.r T5_9.r suffix2902 = some suffix2907 := by decide +kernel

private theorem ok_root_8_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.l suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_8_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.l T5_9.r suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_8_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.l suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_8_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.l T4_4.r T5_9.r suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_8_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.l suffix2907 = some suffix2917 := by decide +kernel

private theorem ok_root_8_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.l T5_9.r suffix2917 = some suffix2918 := by decide +kernel

private theorem ok_root_8_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.l suffix2918 = some suffix2919 := by decide +kernel

private theorem ok_root_8_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_8.r T4_4.r T5_9.r suffix2919 = some suffix2920 := by decide +kernel

private theorem ok_root_8_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.l suffix2920 = some suffix2921 := by decide +kernel

private theorem ok_root_8_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.l T5_9.r suffix2921 = some suffix2921 := by decide +kernel

private theorem ok_root_8_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.l suffix2921 = some suffix2921 := by decide +kernel

private theorem ok_root_8_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.l T4_4.r T5_9.r suffix2921 = some suffix2921 := by decide +kernel

private theorem ok_root_8_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.l suffix2921 = some suffix2935 := by decide +kernel

private theorem ok_root_8_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.l T5_9.r suffix2935 = some suffix2936 := by decide +kernel

private theorem ok_root_8_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.l suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_8_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_8.r T4_4.r T5_9.r suffix2937 = some suffix2938 := by decide +kernel

private theorem ok_root_8_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.l suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.l T5_9.r suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.l suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.l T4_4.r T5_9.r suffix2938 = some suffix2938 := by decide +kernel

private theorem ok_root_8_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.l suffix2938 = some suffix2943 := by decide +kernel

private theorem ok_root_8_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.l T5_9.r suffix2943 = some suffix2944 := by decide +kernel

private theorem ok_root_8_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.l suffix2944 = some suffix2945 := by decide +kernel

private theorem ok_root_8_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_8.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_8.r T4_4.r T5_9.r suffix2945 = some suffix2945 := by decide +kernel

private theorem ok_root_8_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_4.v).add T5_9.v) T1_1 T2_0 T3_8 T4_4 T5_9 suffix2588 = some suffix2945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_8 T4_4 T5_9 suffix2589 = some suffix2945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2920)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_4_9_b0
            · exact ok_root_8_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_4_9_b2
            · exact ok_root_8_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_8_4_9_b4
            · exact ok_root_8_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2902)
            · exact ok_root_8_4_9_b6
            · exact ok_root_8_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_8_4_9_b8
            · exact ok_root_8_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_8_4_9_b10
            · exact ok_root_8_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2917)
            · exact ok_root_8_4_9_b12
            · exact ok_root_8_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2919)
            · exact ok_root_8_4_9_b14
            · exact ok_root_8_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_8_4_9_b16
            · exact ok_root_8_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
            · exact ok_root_8_4_9_b18
            · exact ok_root_8_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_8_4_9_b20
            · exact ok_root_8_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_8_4_9_b22
            · exact ok_root_8_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_8_4_9_b24
            · exact ok_root_8_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
            · exact ok_root_8_4_9_b26
            · exact ok_root_8_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2943)
            · exact ok_root_8_4_9_b28
            · exact ok_root_8_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
            · exact ok_root_8_4_9_b30
            · exact ok_root_8_4_9_b31

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix2945 = some suffix2947 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2372 = some suffix2947 := by
  have h12 : allH [] run_root_8_4 suffix2947 = some suffix2947 := rfl
  have h11 := prepend (f := run_root_8_4) ok_root_8_4_11 h12
  have h10 := prepend (f := run_root_8_4) ok_root_8_4_10 h11
  have h9 := prepend (f := run_root_8_4) ok_root_8_4_9 h10
  have h8 := prepend (f := run_root_8_4) ok_root_8_4_8 h9
  have h7 := prepend (f := run_root_8_4) ok_root_8_4_7 h8
  have h6 := prepend (f := run_root_8_4) ok_root_8_4_6 h7
  have h5 := prepend (f := run_root_8_4) ok_root_8_4_5 h6
  have h4 := prepend (f := run_root_8_4) ok_root_8_4_4 h5
  have h3 := prepend (f := run_root_8_4) ok_root_8_4_3 h4
  have h2 := prepend (f := run_root_8_4) ok_root_8_4_2 h3
  have h1 := prepend (f := run_root_8_4) ok_root_8_4_1 h2
  have h0 := prepend (f := run_root_8_4) ok_root_8_4_0 h1
  exact h0

private theorem ok_root_8_5 : run_root_8 T4_5 suffix2947 = some suffix2949 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix2949 = some suffix2949 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix2949 = some suffix2949 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2949 = some suffix2951 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix2951 = some suffix2971 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix2971 = some suffix2977 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix2977 = some suffix2980 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix147 = some suffix2980 := by
  have h12 : allH [] run_root_8 suffix2980 = some suffix2980 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add v.v) T1_1 T2_0 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix2980 = some suffix2980 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix2980 = some suffix2980 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix2980 = some suffix2984 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_0 T3_9 T4_3 v

private theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix2984 = some suffix2984 := by decide +kernel

private theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix2984 = some suffix2984 := by decide +kernel

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix2984 = some suffix2984 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix2984 = some suffix2984 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix2984 = some suffix2984 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix2984 = some suffix2985 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix2985 = some suffix2986 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix2986 = some suffix2990 := by decide +kernel

private theorem ok_root_9_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.l suffix2991 = some suffix3002 := by decide +kernel

private theorem ok_root_9_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_8.r suffix3002 = some suffix3020 := by decide +kernel

private theorem ok_root_9_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_8.l suffix3020 = some suffix3042 := by decide +kernel

private theorem ok_root_9_3_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3043 = some suffix3076 := by decide +kernel

private theorem ok_root_9_3_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3076 = some suffix3109 := by decide +kernel

private theorem ok_root_9_3_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3109 = some suffix3142 := by decide +kernel

private theorem ok_root_9_3_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3142 = some suffix3175 := by decide +kernel

private theorem ok_root_9_3_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3175 = some suffix3176 := by decide +kernel

private theorem ok_root_9_3_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3176 = some suffix3177 := by decide +kernel

private theorem ok_root_9_3_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3177 = some suffix3210 := by decide +kernel

private theorem ok_root_9_3_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r suffix3210 = some suffix3243 := by decide +kernel

private theorem ok_root_9_3_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l suffix3243 = some suffix3276 := by decide +kernel

private theorem ok_root_9_3_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r suffix3276 = some suffix3309 := by decide +kernel

private theorem ok_root_9_3_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l suffix3309 = some suffix3342 := by decide +kernel

private theorem ok_root_9_3_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r suffix3342 = some suffix3375 := by decide +kernel

private theorem ok_root_9_3_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l suffix3375 = some suffix3398 := by decide +kernel

private theorem ok_root_9_3_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r suffix3398 = some suffix3399 := by decide +kernel

private theorem ok_root_9_3_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l suffix3399 = some suffix3432 := by decide +kernel

private theorem ok_root_9_3_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r suffix3432 = some suffix3465 := by decide +kernel

private theorem ok_root_9_3_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3465 = some suffix3497 := by decide +kernel

private theorem ok_root_9_3_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3497 = some suffix3530 := by decide +kernel

private theorem ok_root_9_3_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.l suffix3530 = some suffix3563 := by decide +kernel

private theorem ok_root_9_3_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_8.r.r suffix3563 = some suffix3596 := by decide +kernel

private theorem ok_root_9_3_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.l suffix3596 = some suffix3597 := by decide +kernel

private theorem ok_root_9_3_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_8.r.r suffix3597 = some suffix3598 := by decide +kernel

private theorem ok_root_9_3_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.l suffix3598 = some suffix3619 := by decide +kernel

private theorem ok_root_9_3_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_8.r.r suffix3619 = some suffix3650 := by decide +kernel

private theorem ok_root_9_3_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.l suffix3650 = some suffix3683 := by decide +kernel

private theorem ok_root_9_3_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_8.r.r suffix3683 = some suffix3716 := by decide +kernel

private theorem ok_root_9_3_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.l suffix3716 = some suffix3749 := by decide +kernel

private theorem ok_root_9_3_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_8.r.r suffix3749 = some suffix3782 := by decide +kernel

private theorem ok_root_9_3_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.l suffix3782 = some suffix3803 := by decide +kernel

private theorem ok_root_9_3_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_8.r.r suffix3803 = some suffix3826 := by decide +kernel

private theorem ok_root_9_3_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.l suffix3826 = some suffix3857 := by decide +kernel

private theorem ok_root_9_3_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_8.r.r suffix3857 = some suffix3890 := by decide +kernel

private theorem ok_root_9_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_8.r suffix3042 = some suffix3890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_3.r T5_8.r suffix3043 = some suffix3890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3465)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
            · exact ok_root_9_3_8_b3_b0
            · exact ok_root_9_3_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3142)
            · exact ok_root_9_3_8_b3_b2
            · exact ok_root_9_3_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
            · exact ok_root_9_3_8_b3_b4
            · exact ok_root_9_3_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_9_3_8_b3_b6
            · exact ok_root_9_3_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_9_3_8_b3_b8
            · exact ok_root_9_3_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3342)
            · exact ok_root_9_3_8_b3_b10
            · exact ok_root_9_3_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3398)
            · exact ok_root_9_3_8_b3_b12
            · exact ok_root_9_3_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3432)
            · exact ok_root_9_3_8_b3_b14
            · exact ok_root_9_3_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3497)
            · exact ok_root_9_3_8_b3_b16
            · exact ok_root_9_3_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3563)
            · exact ok_root_9_3_8_b3_b18
            · exact ok_root_9_3_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_9_3_8_b3_b20
            · exact ok_root_9_3_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3619)
            · exact ok_root_9_3_8_b3_b22
            · exact ok_root_9_3_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3782)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
            · exact ok_root_9_3_8_b3_b24
            · exact ok_root_9_3_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3749)
            · exact ok_root_9_3_8_b3_b26
            · exact ok_root_9_3_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_9_3_8_b3_b28
            · exact ok_root_9_3_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3857)
            · exact ok_root_9_3_8_b3_b30
            · exact ok_root_9_3_8_b3_b31

private theorem ok_root_9_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_8.l suffix3890 = some suffix3891 := by decide +kernel

private theorem ok_root_9_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_8.r suffix3891 = some suffix3892 := by decide +kernel

private theorem ok_root_9_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_8.l suffix3892 = some suffix3896 := by decide +kernel

private theorem ok_root_9_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_8.r suffix3896 = some suffix3965 := by decide +kernel

private theorem ok_root_9_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_8.l suffix3965 = some suffix3966 := by decide +kernel

private theorem ok_root_9_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_8.r suffix3966 = some suffix3972 := by decide +kernel

private theorem ok_root_9_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_8.l suffix3972 = some suffix3981 := by decide +kernel

private theorem ok_root_9_3_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix3982 = some suffix3996 := by decide +kernel

private theorem ok_root_9_3_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix3996 = some suffix4015 := by decide +kernel

private theorem ok_root_9_3_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix4015 = some suffix4038 := by decide +kernel

private theorem ok_root_9_3_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix4038 = some suffix4071 := by decide +kernel

private theorem ok_root_9_3_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix4071 = some suffix4072 := by decide +kernel

private theorem ok_root_9_3_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix4072 = some suffix4073 := by decide +kernel

private theorem ok_root_9_3_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix4073 = some suffix4095 := by decide +kernel

private theorem ok_root_9_3_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix4095 = some suffix4126 := by decide +kernel

private theorem ok_root_9_3_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix4126 = some suffix4126 := by decide +kernel

private theorem ok_root_9_3_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix4126 = some suffix4127 := by decide +kernel

private theorem ok_root_9_3_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix4127 = some suffix4128 := by decide +kernel

private theorem ok_root_9_3_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix4128 = some suffix4129 := by decide +kernel

private theorem ok_root_9_3_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix4129 = some suffix4129 := by decide +kernel

private theorem ok_root_9_3_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix4129 = some suffix4129 := by decide +kernel

private theorem ok_root_9_3_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix4129 = some suffix4130 := by decide +kernel

private theorem ok_root_9_3_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix4130 = some suffix4131 := by decide +kernel

private theorem ok_root_9_3_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_3.r.l T5_8.r.l suffix4131 = some suffix4150 := by decide +kernel

private theorem ok_root_9_3_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_3.r.l T5_8.r.r suffix4150 = some suffix4170 := by decide +kernel

private theorem ok_root_9_3_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_3.r.r T5_8.r.l suffix4170 = some suffix4197 := by decide +kernel

private theorem ok_root_9_3_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_3.r.r T5_8.r.r suffix4197 = some suffix4230 := by decide +kernel

private theorem ok_root_9_3_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_3.r.l T5_8.r.l suffix4230 = some suffix4239 := by decide +kernel

private theorem ok_root_9_3_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_3.r.l T5_8.r.r suffix4239 = some suffix4251 := by decide +kernel

private theorem ok_root_9_3_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_3.r.r T5_8.r.l suffix4251 = some suffix4281 := by decide +kernel

private theorem ok_root_9_3_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_3.r.r T5_8.r.r suffix4281 = some suffix4314 := by decide +kernel

private theorem ok_root_9_3_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_3.r.l T5_8.r.l suffix4314 = some suffix4315 := by decide +kernel

private theorem ok_root_9_3_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_3.r.l T5_8.r.r suffix4315 = some suffix4316 := by decide +kernel

private theorem ok_root_9_3_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_3.r.r T5_8.r.l suffix4316 = some suffix4317 := by decide +kernel

private theorem ok_root_9_3_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_3.r.r T5_8.r.r suffix4317 = some suffix4318 := by decide +kernel

private theorem ok_root_9_3_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_3.r.l T5_8.r.l suffix4318 = some suffix4319 := by decide +kernel

private theorem ok_root_9_3_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_3.r.l T5_8.r.r suffix4319 = some suffix4320 := by decide +kernel

private theorem ok_root_9_3_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_3.r.r T5_8.r.l suffix4320 = some suffix4321 := by decide +kernel

private theorem ok_root_9_3_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_3.r.r T5_8.r.r suffix4321 = some suffix4332 := by decide +kernel

private theorem ok_root_9_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_8.r suffix3981 = some suffix4332 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.l T4_3.r T5_8.r suffix3982 = some suffix4332
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4015)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
            · exact ok_root_9_3_8_b11_b0
            · exact ok_root_9_3_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4038)
            · exact ok_root_9_3_8_b11_b2
            · exact ok_root_9_3_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_9_3_8_b11_b4
            · exact ok_root_9_3_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4095)
            · exact ok_root_9_3_8_b11_b6
            · exact ok_root_9_3_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
            · exact ok_root_9_3_8_b11_b8
            · exact ok_root_9_3_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
            · exact ok_root_9_3_8_b11_b10
            · exact ok_root_9_3_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_9_3_8_b11_b12
            · exact ok_root_9_3_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
            · exact ok_root_9_3_8_b11_b14
            · exact ok_root_9_3_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4150)
            · exact ok_root_9_3_8_b11_b16
            · exact ok_root_9_3_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_9_3_8_b11_b18
            · exact ok_root_9_3_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4239)
            · exact ok_root_9_3_8_b11_b20
            · exact ok_root_9_3_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
            · exact ok_root_9_3_8_b11_b22
            · exact ok_root_9_3_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
            · exact ok_root_9_3_8_b11_b24
            · exact ok_root_9_3_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4317)
            · exact ok_root_9_3_8_b11_b26
            · exact ok_root_9_3_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
            · exact ok_root_9_3_8_b11_b28
            · exact ok_root_9_3_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_9_3_8_b11_b30
            · exact ok_root_9_3_8_b11_b31

private theorem ok_root_9_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_8.l suffix4332 = some suffix4333 := by decide +kernel

private theorem ok_root_9_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_8.r suffix4333 = some suffix4334 := by decide +kernel

private theorem ok_root_9_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_8.l suffix4334 = some suffix4337 := by decide +kernel

private theorem ok_root_9_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_8.r suffix4337 = some suffix4410 := by decide +kernel

private theorem ok_root_9_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_8.l suffix4410 = some suffix4412 := by decide +kernel

private theorem ok_root_9_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_8.r suffix4412 = some suffix4417 := by decide +kernel

private theorem ok_root_9_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_8.l suffix4417 = some suffix4424 := by decide +kernel

private theorem ok_root_9_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_8.r suffix4424 = some suffix4633 := by decide +kernel

private theorem ok_root_9_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_8.l suffix4633 = some suffix4633 := by decide +kernel

private theorem ok_root_9_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_8.r suffix4633 = some suffix4633 := by decide +kernel

private theorem ok_root_9_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_8.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_9_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_8.r suffix4634 = some suffix4639 := by decide +kernel

private theorem ok_root_9_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_8.l suffix4639 = some suffix4640 := by decide +kernel

private theorem ok_root_9_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_8.r suffix4640 = some suffix4641 := by decide +kernel

private theorem ok_root_9_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_8.l suffix4641 = some suffix4642 := by decide +kernel

private theorem ok_root_9_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_8.r suffix4642 = some suffix4753 := by decide +kernel

private theorem ok_root_9_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_8.l suffix4753 = some suffix4754 := by decide +kernel

private theorem ok_root_9_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_8.r suffix4754 = some suffix4755 := by decide +kernel

private theorem ok_root_9_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.l suffix4755 = some suffix4756 := by decide +kernel

private theorem ok_root_9_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.r suffix4756 = some suffix4777 := by decide +kernel

private theorem ok_root_9_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add T5_8.v) T1_1 T2_0 T3_9 T4_3 T5_8 suffix2990 = some suffix4777 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_3 T5_8 suffix2991 = some suffix4777
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
            · exact ok_root_9_3_8_b0
            · exact ok_root_9_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
            · exact ok_root_9_3_8_b2
            · exact ok_root_9_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_9_3_8_b4
            · exact ok_root_9_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
            · exact ok_root_9_3_8_b6
            · exact ok_root_9_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3966)
            · exact ok_root_9_3_8_b8
            · exact ok_root_9_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_9_3_8_b10
            · exact ok_root_9_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_9_3_8_b12
            · exact ok_root_9_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
            · exact ok_root_9_3_8_b14
            · exact ok_root_9_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_9_3_8_b16
            · exact ok_root_9_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
            · exact ok_root_9_3_8_b18
            · exact ok_root_9_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
            · exact ok_root_9_3_8_b20
            · exact ok_root_9_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_9_3_8_b22
            · exact ok_root_9_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
            · exact ok_root_9_3_8_b24
            · exact ok_root_9_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4642)
            · exact ok_root_9_3_8_b26
            · exact ok_root_9_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_9_3_8_b28
            · exact ok_root_9_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4756)
            · exact ok_root_9_3_8_b30
            · exact ok_root_9_3_8_b31

private theorem ok_root_9_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.l suffix4778 = some suffix4779 := by decide +kernel

private theorem ok_root_9_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.r suffix4779 = some suffix4779 := by decide +kernel

private theorem ok_root_9_3_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l suffix4780 = some suffix4781 := by decide +kernel

private theorem ok_root_9_3_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r suffix4781 = some suffix4782 := by decide +kernel

private theorem ok_root_9_3_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l suffix4782 = some suffix4815 := by decide +kernel

private theorem ok_root_9_3_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r suffix4815 = some suffix4848 := by decide +kernel

private theorem ok_root_9_3_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l suffix4848 = some suffix4849 := by decide +kernel

private theorem ok_root_9_3_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r suffix4849 = some suffix4850 := by decide +kernel

private theorem ok_root_9_3_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l suffix4850 = some suffix4883 := by decide +kernel

private theorem ok_root_9_3_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r suffix4883 = some suffix4884 := by decide +kernel

private theorem ok_root_9_3_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l suffix4884 = some suffix4885 := by decide +kernel

private theorem ok_root_9_3_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r suffix4885 = some suffix4886 := by decide +kernel

private theorem ok_root_9_3_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l suffix4886 = some suffix4919 := by decide +kernel

private theorem ok_root_9_3_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r suffix4919 = some suffix4920 := by decide +kernel

private theorem ok_root_9_3_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l suffix4920 = some suffix4921 := by decide +kernel

private theorem ok_root_9_3_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r suffix4921 = some suffix4922 := by decide +kernel

private theorem ok_root_9_3_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l suffix4922 = some suffix4955 := by decide +kernel

private theorem ok_root_9_3_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r suffix4955 = some suffix4956 := by decide +kernel

private theorem ok_root_9_3_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l suffix4956 = some suffix4957 := by decide +kernel

private theorem ok_root_9_3_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r suffix4957 = some suffix4958 := by decide +kernel

private theorem ok_root_9_3_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l suffix4958 = some suffix4991 := by decide +kernel

private theorem ok_root_9_3_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r suffix4991 = some suffix4992 := by decide +kernel

private theorem ok_root_9_3_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l suffix4992 = some suffix4993 := by decide +kernel

private theorem ok_root_9_3_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r suffix4993 = some suffix4993 := by decide +kernel

private theorem ok_root_9_3_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l suffix4993 = some suffix5024 := by decide +kernel

private theorem ok_root_9_3_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r suffix5024 = some suffix5025 := by decide +kernel

private theorem ok_root_9_3_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l suffix5025 = some suffix5026 := by decide +kernel

private theorem ok_root_9_3_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r suffix5026 = some suffix5027 := by decide +kernel

private theorem ok_root_9_3_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l suffix5027 = some suffix5060 := by decide +kernel

private theorem ok_root_9_3_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r suffix5060 = some suffix5061 := by decide +kernel

private theorem ok_root_9_3_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l suffix5061 = some suffix5062 := by decide +kernel

private theorem ok_root_9_3_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r suffix5062 = some suffix5063 := by decide +kernel

private theorem ok_root_9_3_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l suffix5063 = some suffix5096 := by decide +kernel

private theorem ok_root_9_3_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r suffix5096 = some suffix5097 := by decide +kernel

private theorem ok_root_9_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.l suffix4779 = some suffix5097 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.l suffix4780 = some suffix5097
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_9_3_9_b2_b0
            · exact ok_root_9_3_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_9_3_9_b2_b2
            · exact ok_root_9_3_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
            · exact ok_root_9_3_9_b2_b4
            · exact ok_root_9_3_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
            · exact ok_root_9_3_9_b2_b6
            · exact ok_root_9_3_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_9_3_9_b2_b8
            · exact ok_root_9_3_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_9_3_9_b2_b10
            · exact ok_root_9_3_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
            · exact ok_root_9_3_9_b2_b12
            · exact ok_root_9_3_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_9_3_9_b2_b14
            · exact ok_root_9_3_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
            · exact ok_root_9_3_9_b2_b16
            · exact ok_root_9_3_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_9_3_9_b2_b18
            · exact ok_root_9_3_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
            · exact ok_root_9_3_9_b2_b20
            · exact ok_root_9_3_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
            · exact ok_root_9_3_9_b2_b22
            · exact ok_root_9_3_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5026)
            · exact ok_root_9_3_9_b2_b24
            · exact ok_root_9_3_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5060)
            · exact ok_root_9_3_9_b2_b26
            · exact ok_root_9_3_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_9_3_9_b2_b28
            · exact ok_root_9_3_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
            · exact ok_root_9_3_9_b2_b30
            · exact ok_root_9_3_9_b2_b31

private theorem ok_root_9_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.r suffix5097 = some suffix5106 := by decide +kernel

private theorem ok_root_9_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.l suffix5106 = some suffix5106 := by decide +kernel

private theorem ok_root_9_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.r suffix5106 = some suffix5106 := by decide +kernel

private theorem ok_root_9_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.l suffix5106 = some suffix5142 := by decide +kernel

private theorem ok_root_9_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.r suffix5142 = some suffix5143 := by decide +kernel

private theorem ok_root_9_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.l suffix5143 = some suffix5144 := by decide +kernel

private theorem ok_root_9_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.r suffix5144 = some suffix5144 := by decide +kernel

private theorem ok_root_9_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.l suffix5144 = some suffix5267 := by decide +kernel

private theorem ok_root_9_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.r suffix5267 = some suffix5268 := by decide +kernel

private theorem ok_root_9_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.l suffix5268 = some suffix5268 := by decide +kernel

private theorem ok_root_9_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.r suffix5268 = some suffix5268 := by decide +kernel

private theorem ok_root_9_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.l suffix5268 = some suffix5301 := by decide +kernel

private theorem ok_root_9_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.r suffix5301 = some suffix5302 := by decide +kernel

private theorem ok_root_9_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.l suffix5302 = some suffix5303 := by decide +kernel

private theorem ok_root_9_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.r suffix5303 = some suffix5303 := by decide +kernel

private theorem ok_root_9_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.l suffix5303 = some suffix5347 := by decide +kernel

private theorem ok_root_9_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.r suffix5347 = some suffix5348 := by decide +kernel

private theorem ok_root_9_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.l suffix5348 = some suffix5348 := by decide +kernel

private theorem ok_root_9_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.r suffix5348 = some suffix5348 := by decide +kernel

private theorem ok_root_9_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.l suffix5348 = some suffix5352 := by decide +kernel

private theorem ok_root_9_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.r suffix5352 = some suffix5352 := by decide +kernel

private theorem ok_root_9_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.l suffix5352 = some suffix5353 := by decide +kernel

private theorem ok_root_9_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.r suffix5353 = some suffix5353 := by decide +kernel

private theorem ok_root_9_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.l suffix5353 = some suffix5396 := by decide +kernel

private theorem ok_root_9_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.r suffix5396 = some suffix5397 := by decide +kernel

private theorem ok_root_9_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.l suffix5397 = some suffix5397 := by decide +kernel

private theorem ok_root_9_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.r suffix5397 = some suffix5397 := by decide +kernel

private theorem ok_root_9_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.l suffix5397 = some suffix5404 := by decide +kernel

private theorem ok_root_9_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.r suffix5404 = some suffix5405 := by decide +kernel

private theorem ok_root_9_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add T5_9.v) T1_1 T2_0 T3_9 T4_3 T5_9 suffix4777 = some suffix5405 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_3 T5_9 suffix4778 = some suffix5405
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5302)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_9_3_9_b0
            · exact ok_root_9_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
            · exact ok_root_9_3_9_b2
            · exact ok_root_9_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
            · exact ok_root_9_3_9_b4
            · exact ok_root_9_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_9_3_9_b6
            · exact ok_root_9_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_9_3_9_b8
            · exact ok_root_9_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
            · exact ok_root_9_3_9_b10
            · exact ok_root_9_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
            · exact ok_root_9_3_9_b12
            · exact ok_root_9_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_9_3_9_b14
            · exact ok_root_9_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
            · exact ok_root_9_3_9_b16
            · exact ok_root_9_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_9_3_9_b18
            · exact ok_root_9_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_9_3_9_b20
            · exact ok_root_9_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_9_3_9_b22
            · exact ok_root_9_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_9_3_9_b24
            · exact ok_root_9_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_9_3_9_b26
            · exact ok_root_9_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
            · exact ok_root_9_3_9_b28
            · exact ok_root_9_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_9_3_9_b30
            · exact ok_root_9_3_9_b31

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix5405 = some suffix5406 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix2984 = some suffix5406 := by
  have h12 : allH [] run_root_9_3 suffix5406 = some suffix5406 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

private noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_0 T3_9 T4_4 v

private theorem ok_root_9_4_0 : run_root_9_4 T5_0 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_1 : run_root_9_4 T5_1 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix5406 = some suffix5406 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix5406 = some suffix5407 := by decide +kernel

private theorem ok_root_9_4_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.l suffix5408 = some suffix5409 := by decide +kernel

private theorem ok_root_9_4_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l suffix5410 = some suffix5443 := by decide +kernel

private theorem ok_root_9_4_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r suffix5443 = some suffix5476 := by decide +kernel

private theorem ok_root_9_4_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l suffix5476 = some suffix5477 := by decide +kernel

private theorem ok_root_9_4_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r suffix5477 = some suffix5510 := by decide +kernel

private theorem ok_root_9_4_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l suffix5510 = some suffix5543 := by decide +kernel

private theorem ok_root_9_4_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r suffix5543 = some suffix5576 := by decide +kernel

private theorem ok_root_9_4_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l suffix5576 = some suffix5577 := by decide +kernel

private theorem ok_root_9_4_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r suffix5577 = some suffix5610 := by decide +kernel

private theorem ok_root_9_4_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l suffix5610 = some suffix5643 := by decide +kernel

private theorem ok_root_9_4_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r suffix5643 = some suffix5676 := by decide +kernel

private theorem ok_root_9_4_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l suffix5676 = some suffix5677 := by decide +kernel

private theorem ok_root_9_4_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r suffix5677 = some suffix5710 := by decide +kernel

private theorem ok_root_9_4_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l suffix5710 = some suffix5743 := by decide +kernel

private theorem ok_root_9_4_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r suffix5743 = some suffix5776 := by decide +kernel

private theorem ok_root_9_4_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l suffix5776 = some suffix5777 := by decide +kernel

private theorem ok_root_9_4_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r suffix5777 = some suffix5810 := by decide +kernel

private theorem ok_root_9_4_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.l suffix5810 = some suffix5841 := by decide +kernel

private theorem ok_root_9_4_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_8.r.r suffix5841 = some suffix5874 := by decide +kernel

private theorem ok_root_9_4_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.l suffix5874 = some suffix5875 := by decide +kernel

private theorem ok_root_9_4_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_8.r.r suffix5875 = some suffix5876 := by decide +kernel

private theorem ok_root_9_4_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.l suffix5876 = some suffix5877 := by decide +kernel

private theorem ok_root_9_4_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_8.r.r suffix5877 = some suffix5910 := by decide +kernel

private theorem ok_root_9_4_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.l suffix5910 = some suffix5911 := by decide +kernel

private theorem ok_root_9_4_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_8.r.r suffix5911 = some suffix5943 := by decide +kernel

private theorem ok_root_9_4_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.l suffix5943 = some suffix5974 := by decide +kernel

private theorem ok_root_9_4_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_8.r.r suffix5974 = some suffix6007 := by decide +kernel

private theorem ok_root_9_4_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6007 = some suffix6008 := by decide +kernel

private theorem ok_root_9_4_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6008 = some suffix6041 := by decide +kernel

private theorem ok_root_9_4_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6041 = some suffix6074 := by decide +kernel

private theorem ok_root_9_4_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6074 = some suffix6107 := by decide +kernel

private theorem ok_root_9_4_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6107 = some suffix6108 := by decide +kernel

private theorem ok_root_9_4_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6108 = some suffix6141 := by decide +kernel

private theorem ok_root_9_4_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.r suffix5409 = some suffix6141 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_4.l T5_8.r suffix5410 = some suffix6141
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5443)
            · exact ok_root_9_4_8_b1_b0
            · exact ok_root_9_4_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5477)
            · exact ok_root_9_4_8_b1_b2
            · exact ok_root_9_4_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5543)
            · exact ok_root_9_4_8_b1_b4
            · exact ok_root_9_4_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
            · exact ok_root_9_4_8_b1_b6
            · exact ok_root_9_4_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5643)
            · exact ok_root_9_4_8_b1_b8
            · exact ok_root_9_4_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
            · exact ok_root_9_4_8_b1_b10
            · exact ok_root_9_4_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5743)
            · exact ok_root_9_4_8_b1_b12
            · exact ok_root_9_4_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5777)
            · exact ok_root_9_4_8_b1_b14
            · exact ok_root_9_4_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5841)
            · exact ok_root_9_4_8_b1_b16
            · exact ok_root_9_4_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5875)
            · exact ok_root_9_4_8_b1_b18
            · exact ok_root_9_4_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5877)
            · exact ok_root_9_4_8_b1_b20
            · exact ok_root_9_4_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5911)
            · exact ok_root_9_4_8_b1_b22
            · exact ok_root_9_4_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6007)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5974)
            · exact ok_root_9_4_8_b1_b24
            · exact ok_root_9_4_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6008)
            · exact ok_root_9_4_8_b1_b26
            · exact ok_root_9_4_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
            · exact ok_root_9_4_8_b1_b28
            · exact ok_root_9_4_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_9_4_8_b1_b30
            · exact ok_root_9_4_8_b1_b31

private theorem ok_root_9_4_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.l suffix6141 = some suffix6142 := by decide +kernel

private theorem ok_root_9_4_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_8.r suffix6142 = some suffix6186 := by decide +kernel

private theorem ok_root_9_4_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.l suffix6186 = some suffix6187 := by decide +kernel

private theorem ok_root_9_4_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6188 = some suffix6189 := by decide +kernel

private theorem ok_root_9_4_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6189 = some suffix6222 := by decide +kernel

private theorem ok_root_9_4_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6222 = some suffix6223 := by decide +kernel

private theorem ok_root_9_4_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6223 = some suffix6254 := by decide +kernel

private theorem ok_root_9_4_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l suffix6254 = some suffix6255 := by decide +kernel

private theorem ok_root_9_4_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r suffix6255 = some suffix6256 := by decide +kernel

private theorem ok_root_9_4_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l suffix6256 = some suffix6256 := by decide +kernel

private theorem ok_root_9_4_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r suffix6256 = some suffix6257 := by decide +kernel

private theorem ok_root_9_4_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l suffix6257 = some suffix6278 := by decide +kernel

private theorem ok_root_9_4_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r suffix6278 = some suffix6311 := by decide +kernel

private theorem ok_root_9_4_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l suffix6311 = some suffix6312 := by decide +kernel

private theorem ok_root_9_4_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r suffix6312 = some suffix6345 := by decide +kernel

private theorem ok_root_9_4_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l suffix6345 = some suffix6346 := by decide +kernel

private theorem ok_root_9_4_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r suffix6346 = some suffix6347 := by decide +kernel

private theorem ok_root_9_4_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l suffix6347 = some suffix6348 := by decide +kernel

private theorem ok_root_9_4_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r suffix6348 = some suffix6365 := by decide +kernel

private theorem ok_root_9_4_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6365 = some suffix6366 := by decide +kernel

private theorem ok_root_9_4_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6366 = some suffix6384 := by decide +kernel

private theorem ok_root_9_4_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6384 = some suffix6385 := by decide +kernel

private theorem ok_root_9_4_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6385 = some suffix6408 := by decide +kernel

private theorem ok_root_9_4_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.l suffix6408 = some suffix6408 := by decide +kernel

private theorem ok_root_9_4_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_8.r.r suffix6408 = some suffix6409 := by decide +kernel

private theorem ok_root_9_4_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.l suffix6409 = some suffix6409 := by decide +kernel

private theorem ok_root_9_4_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_8.r.r suffix6409 = some suffix6410 := by decide +kernel

private theorem ok_root_9_4_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.l suffix6410 = some suffix6411 := by decide +kernel

private theorem ok_root_9_4_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_8.r.r suffix6411 = some suffix6443 := by decide +kernel

private theorem ok_root_9_4_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.l suffix6443 = some suffix6444 := by decide +kernel

private theorem ok_root_9_4_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_8.r.r suffix6444 = some suffix6477 := by decide +kernel

private theorem ok_root_9_4_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.l suffix6477 = some suffix6478 := by decide +kernel

private theorem ok_root_9_4_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_8.r.r suffix6478 = some suffix6488 := by decide +kernel

private theorem ok_root_9_4_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.l suffix6488 = some suffix6489 := by decide +kernel

private theorem ok_root_9_4_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_8.r.r suffix6489 = some suffix6505 := by decide +kernel

private theorem ok_root_9_4_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.r suffix6187 = some suffix6505 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.r suffix6188 = some suffix6505
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_9_4_8_b5_b0
            · exact ok_root_9_4_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_9_4_8_b5_b2
            · exact ok_root_9_4_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6255)
            · exact ok_root_9_4_8_b5_b4
            · exact ok_root_9_4_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
            · exact ok_root_9_4_8_b5_b6
            · exact ok_root_9_4_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6278)
            · exact ok_root_9_4_8_b5_b8
            · exact ok_root_9_4_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_9_4_8_b5_b10
            · exact ok_root_9_4_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6346)
            · exact ok_root_9_4_8_b5_b12
            · exact ok_root_9_4_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_9_4_8_b5_b14
            · exact ok_root_9_4_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
            · exact ok_root_9_4_8_b5_b16
            · exact ok_root_9_4_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
            · exact ok_root_9_4_8_b5_b18
            · exact ok_root_9_4_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
            · exact ok_root_9_4_8_b5_b20
            · exact ok_root_9_4_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
            · exact ok_root_9_4_8_b5_b22
            · exact ok_root_9_4_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
            · exact ok_root_9_4_8_b5_b24
            · exact ok_root_9_4_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_9_4_8_b5_b26
            · exact ok_root_9_4_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
            · exact ok_root_9_4_8_b5_b28
            · exact ok_root_9_4_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
            · exact ok_root_9_4_8_b5_b30
            · exact ok_root_9_4_8_b5_b31

private theorem ok_root_9_4_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.l suffix6505 = some suffix6505 := by decide +kernel

private theorem ok_root_9_4_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.r suffix6505 = some suffix6546 := by decide +kernel

private theorem ok_root_9_4_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.l suffix6546 = some suffix6547 := by decide +kernel

private theorem ok_root_9_4_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix6548 = some suffix6565 := by decide +kernel

private theorem ok_root_9_4_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix6565 = some suffix6597 := by decide +kernel

private theorem ok_root_9_4_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix6597 = some suffix6598 := by decide +kernel

private theorem ok_root_9_4_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix6598 = some suffix6599 := by decide +kernel

private theorem ok_root_9_4_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix6599 = some suffix6622 := by decide +kernel

private theorem ok_root_9_4_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix6622 = some suffix6655 := by decide +kernel

private theorem ok_root_9_4_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix6655 = some suffix6656 := by decide +kernel

private theorem ok_root_9_4_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix6656 = some suffix6688 := by decide +kernel

private theorem ok_root_9_4_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix6688 = some suffix6689 := by decide +kernel

private theorem ok_root_9_4_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix6689 = some suffix6690 := by decide +kernel

private theorem ok_root_9_4_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6690 = some suffix6690 := by decide +kernel

private theorem ok_root_9_4_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6690 = some suffix6691 := by decide +kernel

private theorem ok_root_9_4_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6691 = some suffix6692 := by decide +kernel

private theorem ok_root_9_4_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6692 = some suffix6705 := by decide +kernel

private theorem ok_root_9_4_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6705 = some suffix6706 := by decide +kernel

private theorem ok_root_9_4_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6706 = some suffix6712 := by decide +kernel

private theorem ok_root_9_4_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix6712 = some suffix6731 := by decide +kernel

private theorem ok_root_9_4_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix6731 = some suffix6764 := by decide +kernel

private theorem ok_root_9_4_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix6764 = some suffix6765 := by decide +kernel

private theorem ok_root_9_4_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix6765 = some suffix6788 := by decide +kernel

private theorem ok_root_9_4_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix6788 = some suffix6816 := by decide +kernel

private theorem ok_root_9_4_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix6816 = some suffix6849 := by decide +kernel

private theorem ok_root_9_4_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix6849 = some suffix6850 := by decide +kernel

private theorem ok_root_9_4_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix6850 = some suffix6883 := by decide +kernel

private theorem ok_root_9_4_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix6883 = some suffix6884 := by decide +kernel

private theorem ok_root_9_4_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix6884 = some suffix6891 := by decide +kernel

private theorem ok_root_9_4_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6891 = some suffix6891 := by decide +kernel

private theorem ok_root_9_4_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6891 = some suffix6892 := by decide +kernel

private theorem ok_root_9_4_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6892 = some suffix6893 := by decide +kernel

private theorem ok_root_9_4_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6893 = some suffix6913 := by decide +kernel

private theorem ok_root_9_4_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6913 = some suffix6914 := by decide +kernel

private theorem ok_root_9_4_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6914 = some suffix6931 := by decide +kernel

private theorem ok_root_9_4_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.r suffix6547 = some suffix6931 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.r suffix6548 = some suffix6931
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6712)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_9_4_8_b9_b0
            · exact ok_root_9_4_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_9_4_8_b9_b2
            · exact ok_root_9_4_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
            · exact ok_root_9_4_8_b9_b4
            · exact ok_root_9_4_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
            · exact ok_root_9_4_8_b9_b6
            · exact ok_root_9_4_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
            · exact ok_root_9_4_8_b9_b8
            · exact ok_root_9_4_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_9_4_8_b9_b10
            · exact ok_root_9_4_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_9_4_8_b9_b12
            · exact ok_root_9_4_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
            · exact ok_root_9_4_8_b9_b14
            · exact ok_root_9_4_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6731)
            · exact ok_root_9_4_8_b9_b16
            · exact ok_root_9_4_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6765)
            · exact ok_root_9_4_8_b9_b18
            · exact ok_root_9_4_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_9_4_8_b9_b20
            · exact ok_root_9_4_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
            · exact ok_root_9_4_8_b9_b22
            · exact ok_root_9_4_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6884)
            · exact ok_root_9_4_8_b9_b24
            · exact ok_root_9_4_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
            · exact ok_root_9_4_8_b9_b26
            · exact ok_root_9_4_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_9_4_8_b9_b28
            · exact ok_root_9_4_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_9_4_8_b9_b30
            · exact ok_root_9_4_8_b9_b31

private theorem ok_root_9_4_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.l suffix6931 = some suffix6931 := by decide +kernel

private theorem ok_root_9_4_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.r suffix6931 = some suffix6942 := by decide +kernel

private theorem ok_root_9_4_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.l suffix6942 = some suffix6943 := by decide +kernel

private theorem ok_root_9_4_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6944 = some suffix6955 := by decide +kernel

private theorem ok_root_9_4_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6955 = some suffix6987 := by decide +kernel

private theorem ok_root_9_4_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6987 = some suffix6988 := by decide +kernel

private theorem ok_root_9_4_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6988 = some suffix7021 := by decide +kernel

private theorem ok_root_9_4_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l suffix7021 = some suffix7022 := by decide +kernel

private theorem ok_root_9_4_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r suffix7022 = some suffix7029 := by decide +kernel

private theorem ok_root_9_4_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l suffix7029 = some suffix7030 := by decide +kernel

private theorem ok_root_9_4_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r suffix7030 = some suffix7046 := by decide +kernel

private theorem ok_root_9_4_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l suffix7046 = some suffix7047 := by decide +kernel

private theorem ok_root_9_4_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r suffix7047 = some suffix7056 := by decide +kernel

private theorem ok_root_9_4_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l suffix7056 = some suffix7057 := by decide +kernel

private theorem ok_root_9_4_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r suffix7057 = some suffix7068 := by decide +kernel

private theorem ok_root_9_4_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l suffix7068 = some suffix7068 := by decide +kernel

private theorem ok_root_9_4_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r suffix7068 = some suffix7069 := by decide +kernel

private theorem ok_root_9_4_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l suffix7069 = some suffix7069 := by decide +kernel

private theorem ok_root_9_4_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r suffix7069 = some suffix7070 := by decide +kernel

private theorem ok_root_9_4_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l suffix7070 = some suffix7090 := by decide +kernel

private theorem ok_root_9_4_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r suffix7090 = some suffix7123 := by decide +kernel

private theorem ok_root_9_4_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l suffix7123 = some suffix7124 := by decide +kernel

private theorem ok_root_9_4_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r suffix7124 = some suffix7157 := by decide +kernel

private theorem ok_root_9_4_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l suffix7157 = some suffix7158 := by decide +kernel

private theorem ok_root_9_4_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r suffix7158 = some suffix7173 := by decide +kernel

private theorem ok_root_9_4_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l suffix7173 = some suffix7174 := by decide +kernel

private theorem ok_root_9_4_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r suffix7174 = some suffix7199 := by decide +kernel

private theorem ok_root_9_4_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l suffix7199 = some suffix7200 := by decide +kernel

private theorem ok_root_9_4_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r suffix7200 = some suffix7222 := by decide +kernel

private theorem ok_root_9_4_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l suffix7222 = some suffix7223 := by decide +kernel

private theorem ok_root_9_4_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r suffix7223 = some suffix7248 := by decide +kernel

private theorem ok_root_9_4_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l suffix7248 = some suffix7249 := by decide +kernel

private theorem ok_root_9_4_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r suffix7249 = some suffix7250 := by decide +kernel

private theorem ok_root_9_4_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l suffix7250 = some suffix7251 := by decide +kernel

private theorem ok_root_9_4_8_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r suffix7251 = some suffix7252 := by decide +kernel

private theorem ok_root_9_4_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.r suffix6943 = some suffix7252 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.r suffix6944 = some suffix7252
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7070)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7021)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_9_4_8_b13_b0
            · exact ok_root_9_4_8_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6988)
            · exact ok_root_9_4_8_b13_b2
            · exact ok_root_9_4_8_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7022)
            · exact ok_root_9_4_8_b13_b4
            · exact ok_root_9_4_8_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_9_4_8_b13_b6
            · exact ok_root_9_4_8_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_9_4_8_b13_b8
            · exact ok_root_9_4_8_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7057)
            · exact ok_root_9_4_8_b13_b10
            · exact ok_root_9_4_8_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7068)
            · exact ok_root_9_4_8_b13_b12
            · exact ok_root_9_4_8_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7069)
            · exact ok_root_9_4_8_b13_b14
            · exact ok_root_9_4_8_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7090)
            · exact ok_root_9_4_8_b13_b16
            · exact ok_root_9_4_8_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7124)
            · exact ok_root_9_4_8_b13_b18
            · exact ok_root_9_4_8_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7158)
            · exact ok_root_9_4_8_b13_b20
            · exact ok_root_9_4_8_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7174)
            · exact ok_root_9_4_8_b13_b22
            · exact ok_root_9_4_8_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_9_4_8_b13_b24
            · exact ok_root_9_4_8_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7223)
            · exact ok_root_9_4_8_b13_b26
            · exact ok_root_9_4_8_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7249)
            · exact ok_root_9_4_8_b13_b28
            · exact ok_root_9_4_8_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
            · exact ok_root_9_4_8_b13_b30
            · exact ok_root_9_4_8_b13_b31

private theorem ok_root_9_4_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.l suffix7252 = some suffix7253 := by decide +kernel

private theorem ok_root_9_4_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_8.r suffix7253 = some suffix7323 := by decide +kernel

private theorem ok_root_9_4_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.l suffix7323 = some suffix7324 := by decide +kernel

private theorem ok_root_9_4_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_8.r suffix7324 = some suffix7412 := by decide +kernel

private theorem ok_root_9_4_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.l suffix7412 = some suffix7412 := by decide +kernel

private theorem ok_root_9_4_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_8.r suffix7412 = some suffix7413 := by decide +kernel

private theorem ok_root_9_4_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.l suffix7413 = some suffix7414 := by decide +kernel

private theorem ok_root_9_4_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_8.r suffix7414 = some suffix7436 := by decide +kernel

private theorem ok_root_9_4_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.l suffix7436 = some suffix7436 := by decide +kernel

private theorem ok_root_9_4_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_8.r suffix7436 = some suffix7440 := by decide +kernel

private theorem ok_root_9_4_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.l suffix7440 = some suffix7441 := by decide +kernel

private theorem ok_root_9_4_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_8.r suffix7441 = some suffix7559 := by decide +kernel

private theorem ok_root_9_4_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.l suffix7559 = some suffix7559 := by decide +kernel

private theorem ok_root_9_4_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_8.r suffix7559 = some suffix7560 := by decide +kernel

private theorem ok_root_9_4_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.l suffix7560 = some suffix7561 := by decide +kernel

private theorem ok_root_9_4_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_8.r suffix7561 = some suffix7683 := by decide +kernel

private theorem ok_root_9_4_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.l suffix7683 = some suffix7684 := by decide +kernel

private theorem ok_root_9_4_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_8.r suffix7684 = some suffix7697 := by decide +kernel

private theorem ok_root_9_4_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_4.v).add T5_8.v) T1_1 T2_0 T3_9 T4_4 T5_8 suffix5407 = some suffix7697 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_4 T5_8 suffix5408 = some suffix7697
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5409)
            · exact ok_root_9_4_8_b0
            · exact ok_root_9_4_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
            · exact ok_root_9_4_8_b2
            · exact ok_root_9_4_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_9_4_8_b4
            · exact ok_root_9_4_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6505)
            · exact ok_root_9_4_8_b6
            · exact ok_root_9_4_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_9_4_8_b8
            · exact ok_root_9_4_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6931)
            · exact ok_root_9_4_8_b10
            · exact ok_root_9_4_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6943)
            · exact ok_root_9_4_8_b12
            · exact ok_root_9_4_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7253)
            · exact ok_root_9_4_8_b14
            · exact ok_root_9_4_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7440)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_9_4_8_b16
            · exact ok_root_9_4_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
            · exact ok_root_9_4_8_b18
            · exact ok_root_9_4_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7414)
            · exact ok_root_9_4_8_b20
            · exact ok_root_9_4_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7436)
            · exact ok_root_9_4_8_b22
            · exact ok_root_9_4_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7441)
            · exact ok_root_9_4_8_b24
            · exact ok_root_9_4_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7559)
            · exact ok_root_9_4_8_b26
            · exact ok_root_9_4_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
            · exact ok_root_9_4_8_b28
            · exact ok_root_9_4_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7684)
            · exact ok_root_9_4_8_b30
            · exact ok_root_9_4_8_b31

private theorem ok_root_9_4_9_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l suffix7699 = some suffix7732 := by decide +kernel

private theorem ok_root_9_4_9_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r suffix7732 = some suffix7765 := by decide +kernel

private theorem ok_root_9_4_9_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l suffix7765 = some suffix7798 := by decide +kernel

private theorem ok_root_9_4_9_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r suffix7798 = some suffix7831 := by decide +kernel

private theorem ok_root_9_4_9_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l suffix7831 = some suffix7864 := by decide +kernel

private theorem ok_root_9_4_9_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r suffix7864 = some suffix7897 := by decide +kernel

private theorem ok_root_9_4_9_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l suffix7897 = some suffix7930 := by decide +kernel

private theorem ok_root_9_4_9_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r suffix7930 = some suffix7963 := by decide +kernel

private theorem ok_root_9_4_9_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l suffix7963 = some suffix7996 := by decide +kernel

private theorem ok_root_9_4_9_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r suffix7996 = some suffix8029 := by decide +kernel

private theorem ok_root_9_4_9_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l suffix8029 = some suffix8062 := by decide +kernel

private theorem ok_root_9_4_9_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r suffix8062 = some suffix8095 := by decide +kernel

private theorem ok_root_9_4_9_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l suffix8095 = some suffix8128 := by decide +kernel

private theorem ok_root_9_4_9_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r suffix8128 = some suffix8161 := by decide +kernel

private theorem ok_root_9_4_9_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l suffix8161 = some suffix8194 := by decide +kernel

private theorem ok_root_9_4_9_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r suffix8194 = some suffix8227 := by decide +kernel

private theorem ok_root_9_4_9_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.l suffix8227 = some suffix8260 := by decide +kernel

private theorem ok_root_9_4_9_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.l T5_9.l.r suffix8260 = some suffix8261 := by decide +kernel

private theorem ok_root_9_4_9_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.l suffix8261 = some suffix8294 := by decide +kernel

private theorem ok_root_9_4_9_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.l.r T5_9.l.r suffix8294 = some suffix8295 := by decide +kernel

private theorem ok_root_9_4_9_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.l suffix8295 = some suffix8328 := by decide +kernel

private theorem ok_root_9_4_9_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.l T5_9.l.r suffix8328 = some suffix8329 := by decide +kernel

private theorem ok_root_9_4_9_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.l suffix8329 = some suffix8362 := by decide +kernel

private theorem ok_root_9_4_9_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.l.r T5_9.l.r suffix8362 = some suffix8395 := by decide +kernel

private theorem ok_root_9_4_9_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.l suffix8395 = some suffix8428 := by decide +kernel

private theorem ok_root_9_4_9_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.l T5_9.l.r suffix8428 = some suffix8429 := by decide +kernel

private theorem ok_root_9_4_9_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.l suffix8429 = some suffix8462 := by decide +kernel

private theorem ok_root_9_4_9_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.l.r T5_9.l.r suffix8462 = some suffix8463 := by decide +kernel

private theorem ok_root_9_4_9_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.l suffix8463 = some suffix8496 := by decide +kernel

private theorem ok_root_9_4_9_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.l T5_9.l.r suffix8496 = some suffix8497 := by decide +kernel

private theorem ok_root_9_4_9_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.l suffix8497 = some suffix8530 := by decide +kernel

private theorem ok_root_9_4_9_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.l.r T5_9.l.r suffix8530 = some suffix8563 := by decide +kernel

private theorem ok_root_9_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.l suffix7698 = some suffix8563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.l suffix7699 = some suffix8563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8227)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7831)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_9_4_9_b0_b0
            · exact ok_root_9_4_9_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7798)
            · exact ok_root_9_4_9_b0_b2
            · exact ok_root_9_4_9_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7864)
            · exact ok_root_9_4_9_b0_b4
            · exact ok_root_9_4_9_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_9_4_9_b0_b6
            · exact ok_root_9_4_9_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8095)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_9_4_9_b0_b8
            · exact ok_root_9_4_9_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8062)
            · exact ok_root_9_4_9_b0_b10
            · exact ok_root_9_4_9_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8128)
            · exact ok_root_9_4_9_b0_b12
            · exact ok_root_9_4_9_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_9_4_9_b0_b14
            · exact ok_root_9_4_9_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8260)
            · exact ok_root_9_4_9_b0_b16
            · exact ok_root_9_4_9_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_9_4_9_b0_b18
            · exact ok_root_9_4_9_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
            · exact ok_root_9_4_9_b0_b20
            · exact ok_root_9_4_9_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8362)
            · exact ok_root_9_4_9_b0_b22
            · exact ok_root_9_4_9_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
            · exact ok_root_9_4_9_b0_b24
            · exact ok_root_9_4_9_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_9_4_9_b0_b26
            · exact ok_root_9_4_9_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8496)
            · exact ok_root_9_4_9_b0_b28
            · exact ok_root_9_4_9_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8530)
            · exact ok_root_9_4_9_b0_b30
            · exact ok_root_9_4_9_b0_b31

private theorem ok_root_9_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_4.l T5_9.r suffix8563 = some suffix8659 := by decide +kernel

private theorem ok_root_9_4_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.r.l T5_9.l.l suffix8660 = some suffix8693 := by decide +kernel

private theorem ok_root_9_4_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.r.l T5_9.l.r suffix8693 = some suffix8726 := by decide +kernel

private theorem ok_root_9_4_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.r.r T5_9.l.l suffix8726 = some suffix8727 := by decide +kernel

private theorem ok_root_9_4_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_4.r.r T5_9.l.r suffix8727 = some suffix8728 := by decide +kernel

private theorem ok_root_9_4_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.r.l T5_9.l.l suffix8728 = some suffix8761 := by decide +kernel

private theorem ok_root_9_4_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.r.l T5_9.l.r suffix8761 = some suffix8794 := by decide +kernel

private theorem ok_root_9_4_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.r.r T5_9.l.l suffix8794 = some suffix8795 := by decide +kernel

private theorem ok_root_9_4_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_4.r.r T5_9.l.r suffix8795 = some suffix8821 := by decide +kernel

private theorem ok_root_9_4_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.r.l T5_9.l.l suffix8821 = some suffix8850 := by decide +kernel

private theorem ok_root_9_4_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.r.l T5_9.l.r suffix8850 = some suffix8880 := by decide +kernel

private theorem ok_root_9_4_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.r.r T5_9.l.l suffix8880 = some suffix8881 := by decide +kernel

private theorem ok_root_9_4_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_4.r.r T5_9.l.r suffix8881 = some suffix8882 := by decide +kernel

private theorem ok_root_9_4_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.r.l T5_9.l.l suffix8882 = some suffix8915 := by decide +kernel

private theorem ok_root_9_4_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.r.l T5_9.l.r suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_9_4_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.r.r T5_9.l.l suffix8948 = some suffix8967 := by decide +kernel

private theorem ok_root_9_4_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_4.r.r T5_9.l.r suffix8967 = some suffix8994 := by decide +kernel

private theorem ok_root_9_4_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.r.l T5_9.l.l suffix8994 = some suffix8995 := by decide +kernel

private theorem ok_root_9_4_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.r.l T5_9.l.r suffix8995 = some suffix8996 := by decide +kernel

private theorem ok_root_9_4_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.r.r T5_9.l.l suffix8996 = some suffix8997 := by decide +kernel

private theorem ok_root_9_4_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_4.r.r T5_9.l.r suffix8997 = some suffix8998 := by decide +kernel

private theorem ok_root_9_4_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.r.l T5_9.l.l suffix8998 = some suffix8999 := by decide +kernel

private theorem ok_root_9_4_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.r.l T5_9.l.r suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_9_4_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.r.r T5_9.l.l suffix9000 = some suffix9001 := by decide +kernel

private theorem ok_root_9_4_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_4.r.r T5_9.l.r suffix9001 = some suffix9002 := by decide +kernel

private theorem ok_root_9_4_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.r.l T5_9.l.l suffix9002 = some suffix9003 := by decide +kernel

private theorem ok_root_9_4_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.r.l T5_9.l.r suffix9003 = some suffix9004 := by decide +kernel

private theorem ok_root_9_4_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.r.r T5_9.l.l suffix9004 = some suffix9005 := by decide +kernel

private theorem ok_root_9_4_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_4.r.r T5_9.l.r suffix9005 = some suffix9006 := by decide +kernel

private theorem ok_root_9_4_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.r.l T5_9.l.l suffix9006 = some suffix9039 := by decide +kernel

private theorem ok_root_9_4_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.r.l T5_9.l.r suffix9039 = some suffix9072 := by decide +kernel

private theorem ok_root_9_4_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.r.r T5_9.l.l suffix9072 = some suffix9073 := by decide +kernel

private theorem ok_root_9_4_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_4.r.r T5_9.l.r suffix9073 = some suffix9074 := by decide +kernel

private theorem ok_root_9_4_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_9.l suffix8659 = some suffix9074 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_4.r T5_9.l suffix8660 = some suffix9074
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8994)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
            · exact ok_root_9_4_9_b2_b0
            · exact ok_root_9_4_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8727)
            · exact ok_root_9_4_9_b2_b2
            · exact ok_root_9_4_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8761)
            · exact ok_root_9_4_9_b2_b4
            · exact ok_root_9_4_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8795)
            · exact ok_root_9_4_9_b2_b6
            · exact ok_root_9_4_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8850)
            · exact ok_root_9_4_9_b2_b8
            · exact ok_root_9_4_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8881)
            · exact ok_root_9_4_9_b2_b10
            · exact ok_root_9_4_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
            · exact ok_root_9_4_9_b2_b12
            · exact ok_root_9_4_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
            · exact ok_root_9_4_9_b2_b14
            · exact ok_root_9_4_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8998)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8995)
            · exact ok_root_9_4_9_b2_b16
            · exact ok_root_9_4_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8997)
            · exact ok_root_9_4_9_b2_b18
            · exact ok_root_9_4_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
            · exact ok_root_9_4_9_b2_b20
            · exact ok_root_9_4_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_9_4_9_b2_b22
            · exact ok_root_9_4_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9003)
            · exact ok_root_9_4_9_b2_b24
            · exact ok_root_9_4_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9005)
            · exact ok_root_9_4_9_b2_b26
            · exact ok_root_9_4_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9072)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9039)
            · exact ok_root_9_4_9_b2_b28
            · exact ok_root_9_4_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9073)
            · exact ok_root_9_4_9_b2_b30
            · exact ok_root_9_4_9_b2_b31

private theorem ok_root_9_4_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_4.r T5_9.r suffix9074 = some suffix9196 := by decide +kernel

private theorem ok_root_9_4_9_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_9.l.l suffix9197 = some suffix9230 := by decide +kernel

private theorem ok_root_9_4_9_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.l T5_9.l.r suffix9230 = some suffix9256 := by decide +kernel

private theorem ok_root_9_4_9_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_9.l.l suffix9256 = some suffix9289 := by decide +kernel

private theorem ok_root_9_4_9_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.l.r T5_9.l.r suffix9289 = some suffix9322 := by decide +kernel

private theorem ok_root_9_4_9_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_9.l.l suffix9322 = some suffix9323 := by decide +kernel

private theorem ok_root_9_4_9_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.l T5_9.l.r suffix9323 = some suffix9324 := by decide +kernel

private theorem ok_root_9_4_9_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_9.l.l suffix9324 = some suffix9325 := by decide +kernel

private theorem ok_root_9_4_9_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.l.r T5_9.l.r suffix9325 = some suffix9326 := by decide +kernel

private theorem ok_root_9_4_9_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_9.l.l suffix9326 = some suffix9359 := by decide +kernel

private theorem ok_root_9_4_9_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.l T5_9.l.r suffix9359 = some suffix9389 := by decide +kernel

private theorem ok_root_9_4_9_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_9.l.l suffix9389 = some suffix9422 := by decide +kernel

private theorem ok_root_9_4_9_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.l.r T5_9.l.r suffix9422 = some suffix9455 := by decide +kernel

private theorem ok_root_9_4_9_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_9.l.l suffix9455 = some suffix9470 := by decide +kernel

private theorem ok_root_9_4_9_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.l T5_9.l.r suffix9470 = some suffix9471 := by decide +kernel

private theorem ok_root_9_4_9_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_9.l.l suffix9471 = some suffix9503 := by decide +kernel

private theorem ok_root_9_4_9_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.l.r T5_9.l.r suffix9503 = some suffix9530 := by decide +kernel

private theorem ok_root_9_4_9_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_9.l.l suffix9530 = some suffix9556 := by decide +kernel

private theorem ok_root_9_4_9_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.l T5_9.l.r suffix9556 = some suffix9557 := by decide +kernel

private theorem ok_root_9_4_9_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_9.l.l suffix9557 = some suffix9587 := by decide +kernel

private theorem ok_root_9_4_9_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.l.r T5_9.l.r suffix9587 = some suffix9588 := by decide +kernel

private theorem ok_root_9_4_9_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_9.l.l suffix9588 = some suffix9589 := by decide +kernel

private theorem ok_root_9_4_9_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.l T5_9.l.r suffix9589 = some suffix9590 := by decide +kernel

private theorem ok_root_9_4_9_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_9.l.l suffix9590 = some suffix9591 := by decide +kernel

private theorem ok_root_9_4_9_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.l.r T5_9.l.r suffix9591 = some suffix9592 := by decide +kernel

private theorem ok_root_9_4_9_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_9.l.l suffix9592 = some suffix9625 := by decide +kernel

private theorem ok_root_9_4_9_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.l T5_9.l.r suffix9625 = some suffix9626 := by decide +kernel

private theorem ok_root_9_4_9_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_9.l.l suffix9626 = some suffix9659 := by decide +kernel

private theorem ok_root_9_4_9_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.l.r T5_9.l.r suffix9659 = some suffix9692 := by decide +kernel

private theorem ok_root_9_4_9_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_9.l.l suffix9692 = some suffix9705 := by decide +kernel

private theorem ok_root_9_4_9_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.l T5_9.l.r suffix9705 = some suffix9706 := by decide +kernel

private theorem ok_root_9_4_9_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_9.l.l suffix9706 = some suffix9733 := by decide +kernel

private theorem ok_root_9_4_9_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.l.r T5_9.l.r suffix9733 = some suffix9755 := by decide +kernel

private theorem ok_root_9_4_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_9.l suffix9196 = some suffix9755 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.r T4_4.l T5_9.l suffix9197 = some suffix9755
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9530)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9326)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9322)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9230)
            · exact ok_root_9_4_9_b4_b0
            · exact ok_root_9_4_9_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9289)
            · exact ok_root_9_4_9_b4_b2
            · exact ok_root_9_4_9_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9323)
            · exact ok_root_9_4_9_b4_b4
            · exact ok_root_9_4_9_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9325)
            · exact ok_root_9_4_9_b4_b6
            · exact ok_root_9_4_9_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9359)
            · exact ok_root_9_4_9_b4_b8
            · exact ok_root_9_4_9_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9422)
            · exact ok_root_9_4_9_b4_b10
            · exact ok_root_9_4_9_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9470)
            · exact ok_root_9_4_9_b4_b12
            · exact ok_root_9_4_9_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9503)
            · exact ok_root_9_4_9_b4_b14
            · exact ok_root_9_4_9_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9556)
            · exact ok_root_9_4_9_b4_b16
            · exact ok_root_9_4_9_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
            · exact ok_root_9_4_9_b4_b18
            · exact ok_root_9_4_9_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
            · exact ok_root_9_4_9_b4_b20
            · exact ok_root_9_4_9_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9591)
            · exact ok_root_9_4_9_b4_b22
            · exact ok_root_9_4_9_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9625)
            · exact ok_root_9_4_9_b4_b24
            · exact ok_root_9_4_9_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9659)
            · exact ok_root_9_4_9_b4_b26
            · exact ok_root_9_4_9_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9705)
            · exact ok_root_9_4_9_b4_b28
            · exact ok_root_9_4_9_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9733)
            · exact ok_root_9_4_9_b4_b30
            · exact ok_root_9_4_9_b4_b31

private theorem ok_root_9_4_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_9.r suffix9755 = some suffix9772 := by decide +kernel

private theorem ok_root_9_4_9_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.r.l T5_9.l.l suffix9773 = some suffix9806 := by decide +kernel

private theorem ok_root_9_4_9_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.r.l T5_9.l.r suffix9806 = some suffix9839 := by decide +kernel

private theorem ok_root_9_4_9_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.r.r T5_9.l.l suffix9839 = some suffix9840 := by decide +kernel

private theorem ok_root_9_4_9_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.l T4_4.r.r T5_9.l.r suffix9840 = some suffix9860 := by decide +kernel

private theorem ok_root_9_4_9_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.r.l T5_9.l.l suffix9860 = some suffix9861 := by decide +kernel

private theorem ok_root_9_4_9_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.r.l T5_9.l.r suffix9861 = some suffix9862 := by decide +kernel

private theorem ok_root_9_4_9_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.r.r T5_9.l.l suffix9862 = some suffix9863 := by decide +kernel

private theorem ok_root_9_4_9_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.r.r T4_4.r.r T5_9.l.r suffix9863 = some suffix9864 := by decide +kernel

private theorem ok_root_9_4_9_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.r.l T5_9.l.l suffix9864 = some suffix9897 := by decide +kernel

private theorem ok_root_9_4_9_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.r.l T5_9.l.r suffix9897 = some suffix9930 := by decide +kernel

private theorem ok_root_9_4_9_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.r.r T5_9.l.l suffix9930 = some suffix9955 := by decide +kernel

private theorem ok_root_9_4_9_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.l T4_4.r.r T5_9.l.r suffix9955 = some suffix9988 := by decide +kernel

private theorem ok_root_9_4_9_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.r.l T5_9.l.l suffix9988 = some suffix10019 := by decide +kernel

private theorem ok_root_9_4_9_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.r.l T5_9.l.r suffix10019 = some suffix10052 := by decide +kernel

private theorem ok_root_9_4_9_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.r.r T5_9.l.l suffix10052 = some suffix10053 := by decide +kernel

private theorem ok_root_9_4_9_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.r.r T4_4.r.r T5_9.l.r suffix10053 = some suffix10081 := by decide +kernel

private theorem ok_root_9_4_9_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.r.l T5_9.l.l suffix10081 = some suffix10082 := by decide +kernel

private theorem ok_root_9_4_9_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.r.l T5_9.l.r suffix10082 = some suffix10083 := by decide +kernel

private theorem ok_root_9_4_9_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.r.r T5_9.l.l suffix10083 = some suffix10084 := by decide +kernel

private theorem ok_root_9_4_9_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.l T4_4.r.r T5_9.l.r suffix10084 = some suffix10085 := by decide +kernel

private theorem ok_root_9_4_9_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.r.l T5_9.l.l suffix10085 = some suffix10086 := by decide +kernel

private theorem ok_root_9_4_9_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.r.l T5_9.l.r suffix10086 = some suffix10087 := by decide +kernel

private theorem ok_root_9_4_9_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.r.r T5_9.l.l suffix10087 = some suffix10088 := by decide +kernel

private theorem ok_root_9_4_9_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.r.r T4_4.r.r T5_9.l.r suffix10088 = some suffix10089 := by decide +kernel

private theorem ok_root_9_4_9_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.r.l T5_9.l.l suffix10089 = some suffix10122 := by decide +kernel

private theorem ok_root_9_4_9_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.r.l T5_9.l.r suffix10122 = some suffix10155 := by decide +kernel

private theorem ok_root_9_4_9_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.r.r T5_9.l.l suffix10155 = some suffix10156 := by decide +kernel

private theorem ok_root_9_4_9_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.l T4_4.r.r T5_9.l.r suffix10156 = some suffix10157 := by decide +kernel

private theorem ok_root_9_4_9_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.r.l T5_9.l.l suffix10157 = some suffix10183 := by decide +kernel

private theorem ok_root_9_4_9_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.r.l T5_9.l.r suffix10183 = some suffix10213 := by decide +kernel

private theorem ok_root_9_4_9_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.r.r T5_9.l.l suffix10213 = some suffix10214 := by decide +kernel

private theorem ok_root_9_4_9_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.r.r T4_4.r.r T5_9.l.r suffix10214 = some suffix10232 := by decide +kernel

private theorem ok_root_9_4_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_9.l suffix9772 = some suffix10232 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.r T4_4.r T5_9.l suffix9773 = some suffix10232
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10081)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9864)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9860)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
            · exact ok_root_9_4_9_b6_b0
            · exact ok_root_9_4_9_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
            · exact ok_root_9_4_9_b6_b2
            · exact ok_root_9_4_9_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9861)
            · exact ok_root_9_4_9_b6_b4
            · exact ok_root_9_4_9_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9863)
            · exact ok_root_9_4_9_b6_b6
            · exact ok_root_9_4_9_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
            · exact ok_root_9_4_9_b6_b8
            · exact ok_root_9_4_9_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9955)
            · exact ok_root_9_4_9_b6_b10
            · exact ok_root_9_4_9_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
            · exact ok_root_9_4_9_b6_b12
            · exact ok_root_9_4_9_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10053)
            · exact ok_root_9_4_9_b6_b14
            · exact ok_root_9_4_9_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10089)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10085)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10083)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
            · exact ok_root_9_4_9_b6_b16
            · exact ok_root_9_4_9_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10084)
            · exact ok_root_9_4_9_b6_b18
            · exact ok_root_9_4_9_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
            · exact ok_root_9_4_9_b6_b20
            · exact ok_root_9_4_9_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10088)
            · exact ok_root_9_4_9_b6_b22
            · exact ok_root_9_4_9_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10122)
            · exact ok_root_9_4_9_b6_b24
            · exact ok_root_9_4_9_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10156)
            · exact ok_root_9_4_9_b6_b26
            · exact ok_root_9_4_9_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
            · exact ok_root_9_4_9_b6_b28
            · exact ok_root_9_4_9_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10214)
            · exact ok_root_9_4_9_b6_b30
            · exact ok_root_9_4_9_b6_b31

private theorem ok_root_9_4_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_9.r suffix10232 = some suffix10368 := by decide +kernel

private theorem ok_root_9_4_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix10369 = some suffix10402 := by decide +kernel

private theorem ok_root_9_4_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix10402 = some suffix10403 := by decide +kernel

private theorem ok_root_9_4_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix10403 = some suffix10432 := by decide +kernel

private theorem ok_root_9_4_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix10432 = some suffix10433 := by decide +kernel

private theorem ok_root_9_4_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix10433 = some suffix10466 := by decide +kernel

private theorem ok_root_9_4_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix10466 = some suffix10467 := by decide +kernel

private theorem ok_root_9_4_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix10467 = some suffix10500 := by decide +kernel

private theorem ok_root_9_4_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix10500 = some suffix10533 := by decide +kernel

private theorem ok_root_9_4_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix10533 = some suffix10534 := by decide +kernel

private theorem ok_root_9_4_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix10534 = some suffix10535 := by decide +kernel

private theorem ok_root_9_4_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix10535 = some suffix10536 := by decide +kernel

private theorem ok_root_9_4_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix10536 = some suffix10537 := by decide +kernel

private theorem ok_root_9_4_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix10537 = some suffix10554 := by decide +kernel

private theorem ok_root_9_4_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix10554 = some suffix10555 := by decide +kernel

private theorem ok_root_9_4_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix10555 = some suffix10574 := by decide +kernel

private theorem ok_root_9_4_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix10574 = some suffix10575 := by decide +kernel

private theorem ok_root_9_4_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_9.l.l suffix10575 = some suffix10608 := by decide +kernel

private theorem ok_root_9_4_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_9.l.r suffix10608 = some suffix10609 := by decide +kernel

private theorem ok_root_9_4_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_9.l.l suffix10609 = some suffix10639 := by decide +kernel

private theorem ok_root_9_4_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_9.l.r suffix10639 = some suffix10640 := by decide +kernel

private theorem ok_root_9_4_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_9.l.l suffix10640 = some suffix10673 := by decide +kernel

private theorem ok_root_9_4_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_9.l.r suffix10673 = some suffix10674 := by decide +kernel

private theorem ok_root_9_4_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_9.l.l suffix10674 = some suffix10707 := by decide +kernel

private theorem ok_root_9_4_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_9.l.r suffix10707 = some suffix10740 := by decide +kernel

private theorem ok_root_9_4_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_9.l.l suffix10740 = some suffix10741 := by decide +kernel

private theorem ok_root_9_4_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_9.l.r suffix10741 = some suffix10742 := by decide +kernel

private theorem ok_root_9_4_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_9.l.l suffix10742 = some suffix10743 := by decide +kernel

private theorem ok_root_9_4_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_9.l.r suffix10743 = some suffix10744 := by decide +kernel

private theorem ok_root_9_4_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_9.l.l suffix10744 = some suffix10770 := by decide +kernel

private theorem ok_root_9_4_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_9.l.r suffix10770 = some suffix10771 := by decide +kernel

private theorem ok_root_9_4_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_9.l.l suffix10771 = some suffix10798 := by decide +kernel

private theorem ok_root_9_4_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_9.l.r suffix10798 = some suffix10799 := by decide +kernel

private theorem ok_root_9_4_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_9.l suffix10368 = some suffix10799 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.l T4_4.l T5_9.l suffix10369 = some suffix10799
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10575)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10533)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10433)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10402)
            · exact ok_root_9_4_9_b8_b0
            · exact ok_root_9_4_9_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10432)
            · exact ok_root_9_4_9_b8_b2
            · exact ok_root_9_4_9_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10466)
            · exact ok_root_9_4_9_b8_b4
            · exact ok_root_9_4_9_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10500)
            · exact ok_root_9_4_9_b8_b6
            · exact ok_root_9_4_9_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10535)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
            · exact ok_root_9_4_9_b8_b8
            · exact ok_root_9_4_9_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10536)
            · exact ok_root_9_4_9_b8_b10
            · exact ok_root_9_4_9_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
            · exact ok_root_9_4_9_b8_b12
            · exact ok_root_9_4_9_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10574)
            · exact ok_root_9_4_9_b8_b14
            · exact ok_root_9_4_9_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
            · exact ok_root_9_4_9_b8_b16
            · exact ok_root_9_4_9_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
            · exact ok_root_9_4_9_b8_b18
            · exact ok_root_9_4_9_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10673)
            · exact ok_root_9_4_9_b8_b20
            · exact ok_root_9_4_9_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10707)
            · exact ok_root_9_4_9_b8_b22
            · exact ok_root_9_4_9_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10741)
            · exact ok_root_9_4_9_b8_b24
            · exact ok_root_9_4_9_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10743)
            · exact ok_root_9_4_9_b8_b26
            · exact ok_root_9_4_9_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10770)
            · exact ok_root_9_4_9_b8_b28
            · exact ok_root_9_4_9_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10798)
            · exact ok_root_9_4_9_b8_b30
            · exact ok_root_9_4_9_b8_b31

private theorem ok_root_9_4_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_9.r suffix10799 = some suffix10818 := by decide +kernel

private theorem ok_root_9_4_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_9.l suffix10818 = some suffix10923 := by decide +kernel

private theorem ok_root_9_4_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_9.r suffix10923 = some suffix10939 := by decide +kernel

private theorem ok_root_9_4_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_9.l.l suffix10940 = some suffix10973 := by decide +kernel

private theorem ok_root_9_4_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_9.l.r suffix10973 = some suffix10974 := by decide +kernel

private theorem ok_root_9_4_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_9.l.l suffix10974 = some suffix11007 := by decide +kernel

private theorem ok_root_9_4_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_9.l.r suffix11007 = some suffix11040 := by decide +kernel

private theorem ok_root_9_4_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_9.l.l suffix11040 = some suffix11051 := by decide +kernel

private theorem ok_root_9_4_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_9.l.r suffix11051 = some suffix11052 := by decide +kernel

private theorem ok_root_9_4_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_9.l.l suffix11052 = some suffix11083 := by decide +kernel

private theorem ok_root_9_4_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_9.l.r suffix11083 = some suffix11109 := by decide +kernel

private theorem ok_root_9_4_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_9.l.l suffix11109 = some suffix11121 := by decide +kernel

private theorem ok_root_9_4_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_9.l.r suffix11121 = some suffix11122 := by decide +kernel

private theorem ok_root_9_4_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_9.l.l suffix11122 = some suffix11147 := by decide +kernel

private theorem ok_root_9_4_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_9.l.r suffix11147 = some suffix11148 := by decide +kernel

private theorem ok_root_9_4_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_9.l.l suffix11148 = some suffix11149 := by decide +kernel

private theorem ok_root_9_4_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_9.l.r suffix11149 = some suffix11150 := by decide +kernel

private theorem ok_root_9_4_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_9.l.l suffix11150 = some suffix11160 := by decide +kernel

private theorem ok_root_9_4_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_9.l.r suffix11160 = some suffix11161 := by decide +kernel

private theorem ok_root_9_4_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_9.l.l suffix11161 = some suffix11194 := by decide +kernel

private theorem ok_root_9_4_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_9.l.r suffix11194 = some suffix11195 := by decide +kernel

private theorem ok_root_9_4_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_9.l.l suffix11195 = some suffix11228 := by decide +kernel

private theorem ok_root_9_4_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_9.l.r suffix11228 = some suffix11261 := by decide +kernel

private theorem ok_root_9_4_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_9.l.l suffix11261 = some suffix11283 := by decide +kernel

private theorem ok_root_9_4_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_9.l.r suffix11283 = some suffix11284 := by decide +kernel

private theorem ok_root_9_4_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_9.l.l suffix11284 = some suffix11317 := by decide +kernel

private theorem ok_root_9_4_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_9.l.r suffix11317 = some suffix11347 := by decide +kernel

private theorem ok_root_9_4_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_9.l.l suffix11347 = some suffix11367 := by decide +kernel

private theorem ok_root_9_4_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_9.l.r suffix11367 = some suffix11368 := by decide +kernel

private theorem ok_root_9_4_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_9.l.l suffix11368 = some suffix11401 := by decide +kernel

private theorem ok_root_9_4_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_9.l.r suffix11401 = some suffix11402 := by decide +kernel

private theorem ok_root_9_4_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_9.l.l suffix11402 = some suffix11408 := by decide +kernel

private theorem ok_root_9_4_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_9.l.r suffix11408 = some suffix11409 := by decide +kernel

private theorem ok_root_9_4_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_9.l.l suffix11409 = some suffix11437 := by decide +kernel

private theorem ok_root_9_4_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_9.l.r suffix11437 = some suffix11455 := by decide +kernel

private theorem ok_root_9_4_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_9.l suffix10939 = some suffix11455 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.r T4_4.l T5_9.l suffix10940 = some suffix11455
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11161)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11040)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10974)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10973)
            · exact ok_root_9_4_9_b12_b0
            · exact ok_root_9_4_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11007)
            · exact ok_root_9_4_9_b12_b2
            · exact ok_root_9_4_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11051)
            · exact ok_root_9_4_9_b12_b4
            · exact ok_root_9_4_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11083)
            · exact ok_root_9_4_9_b12_b6
            · exact ok_root_9_4_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11121)
            · exact ok_root_9_4_9_b12_b8
            · exact ok_root_9_4_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11147)
            · exact ok_root_9_4_9_b12_b10
            · exact ok_root_9_4_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11149)
            · exact ok_root_9_4_9_b12_b12
            · exact ok_root_9_4_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11160)
            · exact ok_root_9_4_9_b12_b14
            · exact ok_root_9_4_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11194)
            · exact ok_root_9_4_9_b12_b16
            · exact ok_root_9_4_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11228)
            · exact ok_root_9_4_9_b12_b18
            · exact ok_root_9_4_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11283)
            · exact ok_root_9_4_9_b12_b20
            · exact ok_root_9_4_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11317)
            · exact ok_root_9_4_9_b12_b22
            · exact ok_root_9_4_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11367)
            · exact ok_root_9_4_9_b12_b24
            · exact ok_root_9_4_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11401)
            · exact ok_root_9_4_9_b12_b26
            · exact ok_root_9_4_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11408)
            · exact ok_root_9_4_9_b12_b28
            · exact ok_root_9_4_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
            · exact ok_root_9_4_9_b12_b30
            · exact ok_root_9_4_9_b12_b31

private theorem ok_root_9_4_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_9.r suffix11455 = some suffix11472 := by decide +kernel

private theorem ok_root_9_4_9_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.r.l T5_9.l.l suffix11473 = some suffix11506 := by decide +kernel

private theorem ok_root_9_4_9_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.r.l T5_9.l.r suffix11506 = some suffix11539 := by decide +kernel

private theorem ok_root_9_4_9_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.r.r T5_9.l.l suffix11539 = some suffix11553 := by decide +kernel

private theorem ok_root_9_4_9_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.r.r T5_9.l.r suffix11553 = some suffix11579 := by decide +kernel

private theorem ok_root_9_4_9_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.r.l T5_9.l.l suffix11579 = some suffix11611 := by decide +kernel

private theorem ok_root_9_4_9_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.r.l T5_9.l.r suffix11611 = some suffix11644 := by decide +kernel

private theorem ok_root_9_4_9_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.r.r T5_9.l.l suffix11644 = some suffix11658 := by decide +kernel

private theorem ok_root_9_4_9_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.r.r T5_9.l.r suffix11658 = some suffix11690 := by decide +kernel

private theorem ok_root_9_4_9_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.r.l T5_9.l.l suffix11690 = some suffix11704 := by decide +kernel

private theorem ok_root_9_4_9_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.r.l T5_9.l.r suffix11704 = some suffix11705 := by decide +kernel

private theorem ok_root_9_4_9_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.r.r T5_9.l.l suffix11705 = some suffix11706 := by decide +kernel

private theorem ok_root_9_4_9_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.r.r T5_9.l.r suffix11706 = some suffix11707 := by decide +kernel

private theorem ok_root_9_4_9_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.r.l T5_9.l.l suffix11707 = some suffix11721 := by decide +kernel

private theorem ok_root_9_4_9_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.r.l T5_9.l.r suffix11721 = some suffix11722 := by decide +kernel

private theorem ok_root_9_4_9_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.r.r T5_9.l.l suffix11722 = some suffix11723 := by decide +kernel

private theorem ok_root_9_4_9_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.r.r T5_9.l.r suffix11723 = some suffix11724 := by decide +kernel

private theorem ok_root_9_4_9_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.r.l T5_9.l.l suffix11724 = some suffix11757 := by decide +kernel

private theorem ok_root_9_4_9_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.r.l T5_9.l.r suffix11757 = some suffix11790 := by decide +kernel

private theorem ok_root_9_4_9_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.r.r T5_9.l.l suffix11790 = some suffix11791 := by decide +kernel

private theorem ok_root_9_4_9_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.r.r T5_9.l.r suffix11791 = some suffix11821 := by decide +kernel

private theorem ok_root_9_4_9_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.r.l T5_9.l.l suffix11821 = some suffix11854 := by decide +kernel

private theorem ok_root_9_4_9_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.r.l T5_9.l.r suffix11854 = some suffix11887 := by decide +kernel

private theorem ok_root_9_4_9_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.r.r T5_9.l.l suffix11887 = some suffix11888 := by decide +kernel

private theorem ok_root_9_4_9_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.r.r T5_9.l.r suffix11888 = some suffix11921 := by decide +kernel

private theorem ok_root_9_4_9_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.r.l T5_9.l.l suffix11921 = some suffix11947 := by decide +kernel

private theorem ok_root_9_4_9_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.r.l T5_9.l.r suffix11947 = some suffix11977 := by decide +kernel

private theorem ok_root_9_4_9_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.r.r T5_9.l.l suffix11977 = some suffix11978 := by decide +kernel

private theorem ok_root_9_4_9_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.r.r T5_9.l.r suffix11978 = some suffix11979 := by decide +kernel

private theorem ok_root_9_4_9_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.r.l T5_9.l.l suffix11979 = some suffix12011 := by decide +kernel

private theorem ok_root_9_4_9_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.r.l T5_9.l.r suffix12011 = some suffix12044 := by decide +kernel

private theorem ok_root_9_4_9_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.r.r T5_9.l.l suffix12044 = some suffix12045 := by decide +kernel

private theorem ok_root_9_4_9_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.r.r T5_9.l.r suffix12045 = some suffix12069 := by decide +kernel

private theorem ok_root_9_4_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_9.l suffix11472 = some suffix12069 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.r T4_4.r T5_9.l suffix11473 = some suffix12069
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11690)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
            · exact ok_root_9_4_9_b14_b0
            · exact ok_root_9_4_9_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11553)
            · exact ok_root_9_4_9_b14_b2
            · exact ok_root_9_4_9_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11611)
            · exact ok_root_9_4_9_b14_b4
            · exact ok_root_9_4_9_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11658)
            · exact ok_root_9_4_9_b14_b6
            · exact ok_root_9_4_9_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11704)
            · exact ok_root_9_4_9_b14_b8
            · exact ok_root_9_4_9_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11706)
            · exact ok_root_9_4_9_b14_b10
            · exact ok_root_9_4_9_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11721)
            · exact ok_root_9_4_9_b14_b12
            · exact ok_root_9_4_9_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11723)
            · exact ok_root_9_4_9_b14_b14
            · exact ok_root_9_4_9_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11921)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11757)
            · exact ok_root_9_4_9_b14_b16
            · exact ok_root_9_4_9_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
            · exact ok_root_9_4_9_b14_b18
            · exact ok_root_9_4_9_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11854)
            · exact ok_root_9_4_9_b14_b20
            · exact ok_root_9_4_9_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11888)
            · exact ok_root_9_4_9_b14_b22
            · exact ok_root_9_4_9_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11947)
            · exact ok_root_9_4_9_b14_b24
            · exact ok_root_9_4_9_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11978)
            · exact ok_root_9_4_9_b14_b26
            · exact ok_root_9_4_9_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12011)
            · exact ok_root_9_4_9_b14_b28
            · exact ok_root_9_4_9_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12045)
            · exact ok_root_9_4_9_b14_b30
            · exact ok_root_9_4_9_b14_b31

private theorem ok_root_9_4_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_4.r T5_9.r suffix12069 = some suffix12102 := by decide +kernel

private theorem ok_root_9_4_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_9.l suffix12102 = some suffix12198 := by decide +kernel

private theorem ok_root_9_4_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_4.l T5_9.r suffix12198 = some suffix12199 := by decide +kernel

private theorem ok_root_9_4_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_9.l suffix12199 = some suffix12218 := by decide +kernel

private theorem ok_root_9_4_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_4.r T5_9.r suffix12218 = some suffix12219 := by decide +kernel

private theorem ok_root_9_4_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_9.l suffix12219 = some suffix12236 := by decide +kernel

private theorem ok_root_9_4_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_4.l T5_9.r suffix12236 = some suffix12237 := by decide +kernel

private theorem ok_root_9_4_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_9.l suffix12237 = some suffix12254 := by decide +kernel

private theorem ok_root_9_4_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_4.r T5_9.r suffix12254 = some suffix12255 := by decide +kernel

private theorem ok_root_9_4_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_9.l suffix12255 = some suffix12412 := by decide +kernel

private theorem ok_root_9_4_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_4.l T5_9.r suffix12412 = some suffix12413 := by decide +kernel

private theorem ok_root_9_4_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_9.l suffix12413 = some suffix12429 := by decide +kernel

private theorem ok_root_9_4_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_4.r T5_9.r suffix12429 = some suffix12430 := by decide +kernel

private theorem ok_root_9_4_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_9.l suffix12430 = some suffix12623 := by decide +kernel

private theorem ok_root_9_4_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_4.l T5_9.r suffix12623 = some suffix12624 := by decide +kernel

private theorem ok_root_9_4_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_9.l suffix12624 = some suffix12684 := by decide +kernel

private theorem ok_root_9_4_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_4.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_4.r T5_9.r suffix12684 = some suffix12685 := by decide +kernel

private theorem ok_root_9_4_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_4.v).add T5_9.v) T1_1 T2_0 T3_9 T4_4 T5_9 suffix7697 = some suffix12685 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_4 T5_9 suffix7698 = some suffix12685
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12102)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8659)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8563)
            · exact ok_root_9_4_9_b0
            · exact ok_root_9_4_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9074)
            · exact ok_root_9_4_9_b2
            · exact ok_root_9_4_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9755)
            · exact ok_root_9_4_9_b4
            · exact ok_root_9_4_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10232)
            · exact ok_root_9_4_9_b6
            · exact ok_root_9_4_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10939)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10799)
            · exact ok_root_9_4_9_b8
            · exact ok_root_9_4_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_9_4_9_b10
            · exact ok_root_9_4_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11455)
            · exact ok_root_9_4_9_b12
            · exact ok_root_9_4_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12069)
            · exact ok_root_9_4_9_b14
            · exact ok_root_9_4_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12255)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_9_4_9_b16
            · exact ok_root_9_4_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12218)
            · exact ok_root_9_4_9_b18
            · exact ok_root_9_4_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12236)
            · exact ok_root_9_4_9_b20
            · exact ok_root_9_4_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12254)
            · exact ok_root_9_4_9_b22
            · exact ok_root_9_4_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12412)
            · exact ok_root_9_4_9_b24
            · exact ok_root_9_4_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12429)
            · exact ok_root_9_4_9_b26
            · exact ok_root_9_4_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12624)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12623)
            · exact ok_root_9_4_9_b28
            · exact ok_root_9_4_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12684)
            · exact ok_root_9_4_9_b30
            · exact ok_root_9_4_9_b31

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix12685 = some suffix12698 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix12698 = some suffix12698 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5406 = some suffix12698 := by
  have h12 : allH [] run_root_9_4 suffix12698 = some suffix12698 := rfl
  have h11 := prepend (f := run_root_9_4) ok_root_9_4_11 h12
  have h10 := prepend (f := run_root_9_4) ok_root_9_4_10 h11
  have h9 := prepend (f := run_root_9_4) ok_root_9_4_9 h10
  have h8 := prepend (f := run_root_9_4) ok_root_9_4_8 h9
  have h7 := prepend (f := run_root_9_4) ok_root_9_4_7 h8
  have h6 := prepend (f := run_root_9_4) ok_root_9_4_6 h7
  have h5 := prepend (f := run_root_9_4) ok_root_9_4_5 h6
  have h4 := prepend (f := run_root_9_4) ok_root_9_4_4 h5
  have h3 := prepend (f := run_root_9_4) ok_root_9_4_3 h4
  have h2 := prepend (f := run_root_9_4) ok_root_9_4_2 h3
  have h1 := prepend (f := run_root_9_4) ok_root_9_4_1 h2
  have h0 := prepend (f := run_root_9_4) ok_root_9_4_0 h1
  exact h0

private theorem ok_root_9_5 : run_root_9 T4_5 suffix12698 = some suffix12784 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix12784 = some suffix12786 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix12786 = some suffix12786 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix12786 = some suffix12786 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12786 = some suffix12788 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12788 = some suffix12788 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12788 = some suffix12788 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix2980 = some suffix12788 := by
  have h12 : allH [] run_root_9 suffix12788 = some suffix12788 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12788 = some suffix13001 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix13001 = some suffix13007 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_0.v) T1_1 T2_0 L3 L4 L5 suffix0 = some suffix13007 := by
  have h12 : allH [] run_root suffix13007 = some suffix13007 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_0 L3 L4 L5 hs_1_0 = true := by
  rw [Replay01_00.original]
  exact Replay01_00.checked
#print axioms sub2_1_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
