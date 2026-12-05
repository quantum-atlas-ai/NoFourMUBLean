import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_00
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_0.v).add v.v) T1_7 T2_0 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix20 = some suffix74 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add v.v) T1_7 T2_0 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix74 = some suffix76 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix76 = some suffix78 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix78 = some suffix94 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_0 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix94 = some suffix95 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix95 = some suffix101 := by decide +kernel

private theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.l suffix102 = some suffix113 := by decide +kernel

private theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.r suffix113 = some suffix155 := by decide +kernel

private theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.l suffix155 = some suffix157 := by decide +kernel

private theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.r suffix157 = some suffix194 := by decide +kernel

private theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.l suffix194 = some suffix279 := by decide +kernel

private theorem ok_root_2_3_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l suffix280 = some suffix281 := by decide +kernel

private theorem ok_root_2_3_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r suffix281 = some suffix282 := by decide +kernel

private theorem ok_root_2_3_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l suffix282 = some suffix315 := by decide +kernel

private theorem ok_root_2_3_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r suffix315 = some suffix348 := by decide +kernel

private theorem ok_root_2_3_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_2_3_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r suffix349 = some suffix350 := by decide +kernel

private theorem ok_root_2_3_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l suffix350 = some suffix383 := by decide +kernel

private theorem ok_root_2_3_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r suffix383 = some suffix416 := by decide +kernel

private theorem ok_root_2_3_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l suffix416 = some suffix417 := by decide +kernel

private theorem ok_root_2_3_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r suffix417 = some suffix418 := by decide +kernel

private theorem ok_root_2_3_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l suffix418 = some suffix435 := by decide +kernel

private theorem ok_root_2_3_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r suffix435 = some suffix436 := by decide +kernel

private theorem ok_root_2_3_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l suffix436 = some suffix437 := by decide +kernel

private theorem ok_root_2_3_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r suffix437 = some suffix438 := by decide +kernel

private theorem ok_root_2_3_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l suffix438 = some suffix463 := by decide +kernel

private theorem ok_root_2_3_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r suffix463 = some suffix464 := by decide +kernel

private theorem ok_root_2_3_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l suffix464 = some suffix465 := by decide +kernel

private theorem ok_root_2_3_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r suffix465 = some suffix466 := by decide +kernel

private theorem ok_root_2_3_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l suffix466 = some suffix495 := by decide +kernel

private theorem ok_root_2_3_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r suffix495 = some suffix519 := by decide +kernel

private theorem ok_root_2_3_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l suffix519 = some suffix520 := by decide +kernel

private theorem ok_root_2_3_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r suffix520 = some suffix521 := by decide +kernel

private theorem ok_root_2_3_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l suffix521 = some suffix548 := by decide +kernel

private theorem ok_root_2_3_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r suffix548 = some suffix571 := by decide +kernel

private theorem ok_root_2_3_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l suffix571 = some suffix572 := by decide +kernel

private theorem ok_root_2_3_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r suffix572 = some suffix572 := by decide +kernel

private theorem ok_root_2_3_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l suffix572 = some suffix573 := by decide +kernel

private theorem ok_root_2_3_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r suffix573 = some suffix574 := by decide +kernel

private theorem ok_root_2_3_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l suffix574 = some suffix575 := by decide +kernel

private theorem ok_root_2_3_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r suffix575 = some suffix575 := by decide +kernel

private theorem ok_root_2_3_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l suffix575 = some suffix594 := by decide +kernel

private theorem ok_root_2_3_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r suffix594 = some suffix595 := by decide +kernel

private theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.r suffix279 = some suffix595 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.r suffix280 = some suffix595
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
            · exact ok_root_2_3_2_b5_b0
            · exact ok_root_2_3_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
            · exact ok_root_2_3_2_b5_b2
            · exact ok_root_2_3_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
            · exact ok_root_2_3_2_b5_b4
            · exact ok_root_2_3_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
            · exact ok_root_2_3_2_b5_b6
            · exact ok_root_2_3_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_2_3_2_b5_b8
            · exact ok_root_2_3_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_2_3_2_b5_b10
            · exact ok_root_2_3_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_3_2_b5_b12
            · exact ok_root_2_3_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
            · exact ok_root_2_3_2_b5_b14
            · exact ok_root_2_3_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_2_3_2_b5_b16
            · exact ok_root_2_3_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
            · exact ok_root_2_3_2_b5_b18
            · exact ok_root_2_3_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_2_3_2_b5_b20
            · exact ok_root_2_3_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_2_3_2_b5_b22
            · exact ok_root_2_3_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_3_2_b5_b24
            · exact ok_root_2_3_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_2_3_2_b5_b26
            · exact ok_root_2_3_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
            · exact ok_root_2_3_2_b5_b28
            · exact ok_root_2_3_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_2_3_2_b5_b30
            · exact ok_root_2_3_2_b5_b31

private theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_2.l suffix595 = some suffix672 := by decide +kernel

private theorem ok_root_2_3_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix673 = some suffix706 := by decide +kernel

private theorem ok_root_2_3_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix706 = some suffix739 := by decide +kernel

private theorem ok_root_2_3_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix739 = some suffix768 := by decide +kernel

private theorem ok_root_2_3_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix768 = some suffix801 := by decide +kernel

private theorem ok_root_2_3_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix801 = some suffix834 := by decide +kernel

private theorem ok_root_2_3_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix834 = some suffix867 := by decide +kernel

private theorem ok_root_2_3_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix867 = some suffix900 := by decide +kernel

private theorem ok_root_2_3_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix900 = some suffix933 := by decide +kernel

private theorem ok_root_2_3_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix933 = some suffix958 := by decide +kernel

private theorem ok_root_2_3_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix958 = some suffix983 := by decide +kernel

private theorem ok_root_2_3_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix983 = some suffix984 := by decide +kernel

private theorem ok_root_2_3_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix984 = some suffix1009 := by decide +kernel

private theorem ok_root_2_3_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix1009 = some suffix1042 := by decide +kernel

private theorem ok_root_2_3_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix1042 = some suffix1075 := by decide +kernel

private theorem ok_root_2_3_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix1075 = some suffix1108 := by decide +kernel

private theorem ok_root_2_3_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix1108 = some suffix1141 := by decide +kernel

private theorem ok_root_2_3_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix1141 = some suffix1172 := by decide +kernel

private theorem ok_root_2_3_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix1172 = some suffix1205 := by decide +kernel

private theorem ok_root_2_3_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix1205 = some suffix1216 := by decide +kernel

private theorem ok_root_2_3_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix1216 = some suffix1247 := by decide +kernel

private theorem ok_root_2_3_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix1247 = some suffix1280 := by decide +kernel

private theorem ok_root_2_3_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix1280 = some suffix1313 := by decide +kernel

private theorem ok_root_2_3_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix1313 = some suffix1344 := by decide +kernel

private theorem ok_root_2_3_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix1344 = some suffix1377 := by decide +kernel

private theorem ok_root_2_3_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix1377 = some suffix1394 := by decide +kernel

private theorem ok_root_2_3_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix1394 = some suffix1417 := by decide +kernel

private theorem ok_root_2_3_2_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix1417 = some suffix1422 := by decide +kernel

private theorem ok_root_2_3_2_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix1422 = some suffix1443 := by decide +kernel

private theorem ok_root_2_3_2_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix1443 = some suffix1476 := by decide +kernel

private theorem ok_root_2_3_2_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix1476 = some suffix1509 := by decide +kernel

private theorem ok_root_2_3_2_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix1509 = some suffix1538 := by decide +kernel

private theorem ok_root_2_3_2_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix1538 = some suffix1571 := by decide +kernel

private theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_2.r suffix672 = some suffix1571 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_3.r T5_2.r suffix673 = some suffix1571
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_2_3_2_b7_b0
            · exact ok_root_2_3_2_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix768)
            · exact ok_root_2_3_2_b7_b2
            · exact ok_root_2_3_2_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
            · exact ok_root_2_3_2_b7_b4
            · exact ok_root_2_3_2_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_2_3_2_b7_b6
            · exact ok_root_2_3_2_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_3_2_b7_b8
            · exact ok_root_2_3_2_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
            · exact ok_root_2_3_2_b7_b10
            · exact ok_root_2_3_2_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
            · exact ok_root_2_3_2_b7_b12
            · exact ok_root_2_3_2_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
            · exact ok_root_2_3_2_b7_b14
            · exact ok_root_2_3_2_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1172)
            · exact ok_root_2_3_2_b7_b16
            · exact ok_root_2_3_2_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1216)
            · exact ok_root_2_3_2_b7_b18
            · exact ok_root_2_3_2_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_2_3_2_b7_b20
            · exact ok_root_2_3_2_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
            · exact ok_root_2_3_2_b7_b22
            · exact ok_root_2_3_2_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
            · exact ok_root_2_3_2_b7_b24
            · exact ok_root_2_3_2_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_2_3_2_b7_b26
            · exact ok_root_2_3_2_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1476)
            · exact ok_root_2_3_2_b7_b28
            · exact ok_root_2_3_2_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_2_3_2_b7_b30
            · exact ok_root_2_3_2_b7_b31

private theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_2.l suffix1571 = some suffix1572 := by decide +kernel

private theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_2.r suffix1572 = some suffix1573 := by decide +kernel

private theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_2.l suffix1573 = some suffix1573 := by decide +kernel

private theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_2.r suffix1573 = some suffix1574 := by decide +kernel

private theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_2.l suffix1574 = some suffix1577 := by decide +kernel

private theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_2.r suffix1577 = some suffix1586 := by decide +kernel

private theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_2.l suffix1586 = some suffix1591 := by decide +kernel

private theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_2.r suffix1591 = some suffix1715 := by decide +kernel

private theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_2.l suffix1715 = some suffix1716 := by decide +kernel

private theorem ok_root_2_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_2.r suffix1716 = some suffix1717 := by decide +kernel

private theorem ok_root_2_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_2.l suffix1717 = some suffix1717 := by decide +kernel

private theorem ok_root_2_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_2.r suffix1717 = some suffix1718 := by decide +kernel

private theorem ok_root_2_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_2.l suffix1718 = some suffix1719 := by decide +kernel

private theorem ok_root_2_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_2.r suffix1719 = some suffix1728 := by decide +kernel

private theorem ok_root_2_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_2.l suffix1728 = some suffix1734 := by decide +kernel

private theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_2.r suffix1734 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_2.l suffix1858 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_2.r suffix1858 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_2.l suffix1858 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_2.r suffix1858 = some suffix1858 := by decide +kernel

private theorem ok_root_2_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_2.l suffix1858 = some suffix1859 := by decide +kernel

private theorem ok_root_2_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_2.r suffix1859 = some suffix1860 := by decide +kernel

private theorem ok_root_2_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_2.l suffix1860 = some suffix1861 := by decide +kernel

private theorem ok_root_2_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_2.r suffix1861 = some suffix1867 := by decide +kernel

private theorem ok_root_2_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_3.v).add T5_2.v) T1_7 T2_0 T3_2 T4_3 T5_2 suffix101 = some suffix1867 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_2 T4_3 T5_2 suffix102 = some suffix1867
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix113)
            · exact ok_root_2_3_2_b0
            · exact ok_root_2_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_3_2_b2
            · exact ok_root_2_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix279)
            · exact ok_root_2_3_2_b4
            · exact ok_root_2_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_2_3_2_b6
            · exact ok_root_2_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_2_3_2_b8
            · exact ok_root_2_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_2_3_2_b10
            · exact ok_root_2_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
            · exact ok_root_2_3_2_b12
            · exact ok_root_2_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_2_3_2_b14
            · exact ok_root_2_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_2_3_2_b16
            · exact ok_root_2_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
            · exact ok_root_2_3_2_b18
            · exact ok_root_2_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
            · exact ok_root_2_3_2_b20
            · exact ok_root_2_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1734)
            · exact ok_root_2_3_2_b22
            · exact ok_root_2_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_2_3_2_b24
            · exact ok_root_2_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1858)
            · exact ok_root_2_3_2_b26
            · exact ok_root_2_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
            · exact ok_root_2_3_2_b28
            · exact ok_root_2_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1861)
            · exact ok_root_2_3_2_b30
            · exact ok_root_2_3_2_b31

private theorem ok_root_2_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_3.l suffix1868 = some suffix1869 := by decide +kernel

private theorem ok_root_2_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_3.r suffix1869 = some suffix1869 := by decide +kernel

private theorem ok_root_2_3_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_3.l suffix1869 = some suffix1881 := by decide +kernel

private theorem ok_root_2_3_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_3.r suffix1881 = some suffix1882 := by decide +kernel

private theorem ok_root_2_3_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_3.l suffix1882 = some suffix1894 := by decide +kernel

private theorem ok_root_2_3_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_3.r suffix1894 = some suffix1895 := by decide +kernel

private theorem ok_root_2_3_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_3.l.l suffix1896 = some suffix1929 := by decide +kernel

private theorem ok_root_2_3_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_3.l.r suffix1929 = some suffix1930 := by decide +kernel

private theorem ok_root_2_3_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_3.l.l suffix1930 = some suffix1963 := by decide +kernel

private theorem ok_root_2_3_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_3.l.r suffix1963 = some suffix1964 := by decide +kernel

private theorem ok_root_2_3_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_3.l.l suffix1964 = some suffix1997 := by decide +kernel

private theorem ok_root_2_3_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_3.l.r suffix1997 = some suffix1998 := by decide +kernel

private theorem ok_root_2_3_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_3.l.l suffix1998 = some suffix2031 := by decide +kernel

private theorem ok_root_2_3_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_3.l.r suffix2031 = some suffix2064 := by decide +kernel

private theorem ok_root_2_3_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_3.l.l suffix2064 = some suffix2065 := by decide +kernel

private theorem ok_root_2_3_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_3.l.r suffix2065 = some suffix2066 := by decide +kernel

private theorem ok_root_2_3_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_3.l.l suffix2066 = some suffix2067 := by decide +kernel

private theorem ok_root_2_3_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_3.l.r suffix2067 = some suffix2068 := by decide +kernel

private theorem ok_root_2_3_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_3.l.l suffix2068 = some suffix2069 := by decide +kernel

private theorem ok_root_2_3_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_3.l.r suffix2069 = some suffix2070 := by decide +kernel

private theorem ok_root_2_3_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_3.l.l suffix2070 = some suffix2103 := by decide +kernel

private theorem ok_root_2_3_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_3.l.r suffix2103 = some suffix2104 := by decide +kernel

private theorem ok_root_2_3_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_3.l.l suffix2104 = some suffix2105 := by decide +kernel

private theorem ok_root_2_3_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_3.l.r suffix2105 = some suffix2106 := by decide +kernel

private theorem ok_root_2_3_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_3.l.l suffix2106 = some suffix2137 := by decide +kernel

private theorem ok_root_2_3_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_3.l.r suffix2137 = some suffix2138 := by decide +kernel

private theorem ok_root_2_3_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_3.l.l suffix2138 = some suffix2170 := by decide +kernel

private theorem ok_root_2_3_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_3.l.r suffix2170 = some suffix2171 := by decide +kernel

private theorem ok_root_2_3_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_3.l.l suffix2171 = some suffix2204 := by decide +kernel

private theorem ok_root_2_3_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_3.l.r suffix2204 = some suffix2205 := by decide +kernel

private theorem ok_root_2_3_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_3.l.l suffix2205 = some suffix2206 := by decide +kernel

private theorem ok_root_2_3_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_3.l.r suffix2206 = some suffix2207 := by decide +kernel

private theorem ok_root_2_3_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.r T5_3.l.l suffix2207 = some suffix2208 := by decide +kernel

private theorem ok_root_2_3_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.r T5_3.l.r suffix2208 = some suffix2209 := by decide +kernel

private theorem ok_root_2_3_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.l T5_3.l.l suffix2209 = some suffix2210 := by decide +kernel

private theorem ok_root_2_3_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.l T5_3.l.r suffix2210 = some suffix2211 := by decide +kernel

private theorem ok_root_2_3_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.r T5_3.l.l suffix2211 = some suffix2244 := by decide +kernel

private theorem ok_root_2_3_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.r.r T5_3.l.r suffix2244 = some suffix2245 := by decide +kernel

private theorem ok_root_2_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.l suffix1895 = some suffix2245 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.l suffix1896 = some suffix2245
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
            · exact ok_root_2_3_3_b6_b0
            · exact ok_root_2_3_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1963)
            · exact ok_root_2_3_3_b6_b2
            · exact ok_root_2_3_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1997)
            · exact ok_root_2_3_3_b6_b4
            · exact ok_root_2_3_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_2_3_3_b6_b6
            · exact ok_root_2_3_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2068)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2065)
            · exact ok_root_2_3_3_b6_b8
            · exact ok_root_2_3_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_2_3_3_b6_b10
            · exact ok_root_2_3_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_2_3_3_b6_b12
            · exact ok_root_2_3_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2103)
            · exact ok_root_2_3_3_b6_b14
            · exact ok_root_2_3_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2105)
            · exact ok_root_2_3_3_b6_b16
            · exact ok_root_2_3_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_2_3_3_b6_b18
            · exact ok_root_2_3_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2170)
            · exact ok_root_2_3_3_b6_b20
            · exact ok_root_2_3_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_2_3_3_b6_b22
            · exact ok_root_2_3_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_2_3_3_b6_b24
            · exact ok_root_2_3_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_2_3_3_b6_b26
            · exact ok_root_2_3_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
            · exact ok_root_2_3_3_b6_b28
            · exact ok_root_2_3_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2244)
            · exact ok_root_2_3_3_b6_b30
            · exact ok_root_2_3_3_b6_b31

private theorem ok_root_2_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_3.r suffix2245 = some suffix2253 := by decide +kernel

private theorem ok_root_2_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.l suffix2253 = some suffix2253 := by decide +kernel

private theorem ok_root_2_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.l T5_3.r suffix2253 = some suffix2253 := by decide +kernel

private theorem ok_root_2_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.l suffix2253 = some suffix2254 := by decide +kernel

private theorem ok_root_2_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_3.r T5_3.r suffix2254 = some suffix2254 := by decide +kernel

private theorem ok_root_2_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.l suffix2254 = some suffix2255 := by decide +kernel

private theorem ok_root_2_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.l T5_3.r suffix2255 = some suffix2255 := by decide +kernel

private theorem ok_root_2_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.l suffix2255 = some suffix2269 := by decide +kernel

private theorem ok_root_2_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_3.r T5_3.r suffix2269 = some suffix2270 := by decide +kernel

private theorem ok_root_2_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.l suffix2270 = some suffix2271 := by decide +kernel

private theorem ok_root_2_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.l T5_3.r suffix2271 = some suffix2271 := by decide +kernel

private theorem ok_root_2_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.l suffix2271 = some suffix2272 := by decide +kernel

private theorem ok_root_2_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_3.r T5_3.r suffix2272 = some suffix2272 := by decide +kernel

private theorem ok_root_2_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.l suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_2_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.l T5_3.r suffix2273 = some suffix2273 := by decide +kernel

private theorem ok_root_2_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.l suffix2273 = some suffix2289 := by decide +kernel

private theorem ok_root_2_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_3.r T5_3.r suffix2289 = some suffix2290 := by decide +kernel

private theorem ok_root_2_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.l suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_2_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.l T5_3.r suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_2_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.l suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_2_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_3.r T5_3.r suffix2290 = some suffix2290 := by decide +kernel

private theorem ok_root_2_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.l suffix2290 = some suffix2291 := by decide +kernel

private theorem ok_root_2_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.l T5_3.r suffix2291 = some suffix2291 := by decide +kernel

private theorem ok_root_2_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.l suffix2291 = some suffix2295 := by decide +kernel

private theorem ok_root_2_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_3.r T5_3.r suffix2295 = some suffix2296 := by decide +kernel

private theorem ok_root_2_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_3.v).add T5_3.v) T1_7 T2_0 T3_2 T4_3 T5_3 suffix1867 = some suffix2296 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_2 T4_3 T5_3 suffix1868 = some suffix2296
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_2_3_3_b0
            · exact ok_root_2_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1881)
            · exact ok_root_2_3_3_b2
            · exact ok_root_2_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_2_3_3_b4
            · exact ok_root_2_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2245)
            · exact ok_root_2_3_3_b6
            · exact ok_root_2_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_2_3_3_b8
            · exact ok_root_2_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_2_3_3_b10
            · exact ok_root_2_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
            · exact ok_root_2_3_3_b12
            · exact ok_root_2_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_2_3_3_b14
            · exact ok_root_2_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_3_3_b16
            · exact ok_root_2_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_2_3_3_b18
            · exact ok_root_2_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_2_3_3_b20
            · exact ok_root_2_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
            · exact ok_root_2_3_3_b22
            · exact ok_root_2_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_2_3_3_b24
            · exact ok_root_2_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_2_3_3_b26
            · exact ok_root_2_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
            · exact ok_root_2_3_3_b28
            · exact ok_root_2_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
            · exact ok_root_2_3_3_b30
            · exact ok_root_2_3_3_b31

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix2296 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2297 = some suffix2297 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2297 = some suffix2298 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2298 = some suffix2299 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix94 = some suffix2299 := by
  have h12 : allH [] run_root_2_3 suffix2299 = some suffix2299 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

private noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_0 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2299 = some suffix2299 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2299 = some suffix2300 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2300 = some suffix2515 := by decide +kernel

private theorem ok_root_2_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.l suffix2516 = some suffix2517 := by decide +kernel

private theorem ok_root_2_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.l T5_3.r suffix2517 = some suffix2518 := by decide +kernel

private theorem ok_root_2_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.l suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_2_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.l T4_4.r T5_3.r suffix2518 = some suffix2518 := by decide +kernel

private theorem ok_root_2_4_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix2519 = some suffix2551 := by decide +kernel

private theorem ok_root_2_4_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix2551 = some suffix2552 := by decide +kernel

private theorem ok_root_2_4_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix2552 = some suffix2553 := by decide +kernel

private theorem ok_root_2_4_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix2553 = some suffix2554 := by decide +kernel

private theorem ok_root_2_4_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix2554 = some suffix2587 := by decide +kernel

private theorem ok_root_2_4_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix2587 = some suffix2620 := by decide +kernel

private theorem ok_root_2_4_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix2620 = some suffix2653 := by decide +kernel

private theorem ok_root_2_4_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix2653 = some suffix2686 := by decide +kernel

private theorem ok_root_2_4_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix2686 = some suffix2687 := by decide +kernel

private theorem ok_root_2_4_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix2687 = some suffix2688 := by decide +kernel

private theorem ok_root_2_4_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix2688 = some suffix2689 := by decide +kernel

private theorem ok_root_2_4_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix2689 = some suffix2690 := by decide +kernel

private theorem ok_root_2_4_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix2690 = some suffix2723 := by decide +kernel

private theorem ok_root_2_4_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix2723 = some suffix2724 := by decide +kernel

private theorem ok_root_2_4_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix2724 = some suffix2725 := by decide +kernel

private theorem ok_root_2_4_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix2725 = some suffix2726 := by decide +kernel

private theorem ok_root_2_4_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix2726 = some suffix2727 := by decide +kernel

private theorem ok_root_2_4_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix2727 = some suffix2728 := by decide +kernel

private theorem ok_root_2_4_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix2728 = some suffix2729 := by decide +kernel

private theorem ok_root_2_4_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix2729 = some suffix2730 := by decide +kernel

private theorem ok_root_2_4_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix2730 = some suffix2763 := by decide +kernel

private theorem ok_root_2_4_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix2763 = some suffix2764 := by decide +kernel

private theorem ok_root_2_4_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix2764 = some suffix2765 := by decide +kernel

private theorem ok_root_2_4_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix2765 = some suffix2766 := by decide +kernel

private theorem ok_root_2_4_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix2766 = some suffix2767 := by decide +kernel

private theorem ok_root_2_4_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix2767 = some suffix2768 := by decide +kernel

private theorem ok_root_2_4_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix2768 = some suffix2769 := by decide +kernel

private theorem ok_root_2_4_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix2769 = some suffix2769 := by decide +kernel

private theorem ok_root_2_4_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix2769 = some suffix2802 := by decide +kernel

private theorem ok_root_2_4_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix2802 = some suffix2803 := by decide +kernel

private theorem ok_root_2_4_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix2803 = some suffix2804 := by decide +kernel

private theorem ok_root_2_4_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix2804 = some suffix2805 := by decide +kernel

private theorem ok_root_2_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.l suffix2518 = some suffix2805 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.l suffix2519 = some suffix2805
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2726)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2686)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
            · exact ok_root_2_4_3_b4_b0
            · exact ok_root_2_4_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_4_3_b4_b2
            · exact ok_root_2_4_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_2_4_3_b4_b4
            · exact ok_root_2_4_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2653)
            · exact ok_root_2_4_3_b4_b6
            · exact ok_root_2_4_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2690)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2688)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2687)
            · exact ok_root_2_4_3_b4_b8
            · exact ok_root_2_4_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
            · exact ok_root_2_4_3_b4_b10
            · exact ok_root_2_4_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2724)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2723)
            · exact ok_root_2_4_3_b4_b12
            · exact ok_root_2_4_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2725)
            · exact ok_root_2_4_3_b4_b14
            · exact ok_root_2_4_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2766)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2730)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
            · exact ok_root_2_4_3_b4_b16
            · exact ok_root_2_4_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
            · exact ok_root_2_4_3_b4_b18
            · exact ok_root_2_4_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2763)
            · exact ok_root_2_4_3_b4_b20
            · exact ok_root_2_4_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
            · exact ok_root_2_4_3_b4_b22
            · exact ok_root_2_4_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2767)
            · exact ok_root_2_4_3_b4_b24
            · exact ok_root_2_4_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2769)
            · exact ok_root_2_4_3_b4_b26
            · exact ok_root_2_4_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2802)
            · exact ok_root_2_4_3_b4_b28
            · exact ok_root_2_4_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2804)
            · exact ok_root_2_4_3_b4_b30
            · exact ok_root_2_4_3_b4_b31

private theorem ok_root_2_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.r suffix2805 = some suffix2819 := by decide +kernel

private theorem ok_root_2_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.l suffix2819 = some suffix2829 := by decide +kernel

private theorem ok_root_2_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.r suffix2829 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.l suffix2834 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.r suffix2834 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.l suffix2834 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.r suffix2834 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.l suffix2834 = some suffix2844 := by decide +kernel

private theorem ok_root_2_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.r suffix2844 = some suffix2845 := by decide +kernel

private theorem ok_root_2_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.l suffix2845 = some suffix2846 := by decide +kernel

private theorem ok_root_2_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.r suffix2846 = some suffix2847 := by decide +kernel

private theorem ok_root_2_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.l suffix2847 = some suffix2848 := by decide +kernel

private theorem ok_root_2_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.r suffix2848 = some suffix2848 := by decide +kernel

private theorem ok_root_2_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.l suffix2848 = some suffix2848 := by decide +kernel

private theorem ok_root_2_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.r suffix2848 = some suffix2848 := by decide +kernel

private theorem ok_root_2_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.l suffix2848 = some suffix2862 := by decide +kernel

private theorem ok_root_2_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.r suffix2862 = some suffix2863 := by decide +kernel

private theorem ok_root_2_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.l suffix2863 = some suffix2864 := by decide +kernel

private theorem ok_root_2_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.r suffix2864 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.l suffix2865 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.r suffix2865 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.l suffix2865 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.r suffix2865 = some suffix2865 := by decide +kernel

private theorem ok_root_2_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.l suffix2865 = some suffix2870 := by decide +kernel

private theorem ok_root_2_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.r suffix2870 = some suffix2871 := by decide +kernel

private theorem ok_root_2_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.l suffix2871 = some suffix2872 := by decide +kernel

private theorem ok_root_2_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.r suffix2872 = some suffix2872 := by decide +kernel

private theorem ok_root_2_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_4.v).add T5_3.v) T1_7 T2_0 T3_2 T4_4 T5_3 suffix2515 = some suffix2872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_2 T4_4 T5_3 suffix2516 = some suffix2872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
            · exact ok_root_2_4_3_b0
            · exact ok_root_2_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_2_4_3_b2
            · exact ok_root_2_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_2_4_3_b4
            · exact ok_root_2_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
            · exact ok_root_2_4_3_b6
            · exact ok_root_2_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_3_b8
            · exact ok_root_2_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_3_b10
            · exact ok_root_2_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_2_4_3_b12
            · exact ok_root_2_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2846)
            · exact ok_root_2_4_3_b14
            · exact ok_root_2_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_2_4_3_b16
            · exact ok_root_2_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_2_4_3_b18
            · exact ok_root_2_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_2_4_3_b20
            · exact ok_root_2_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_2_4_3_b22
            · exact ok_root_2_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_4_3_b24
            · exact ok_root_2_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_4_3_b26
            · exact ok_root_2_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2870)
            · exact ok_root_2_4_3_b28
            · exact ok_root_2_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_2_4_3_b30
            · exact ok_root_2_4_3_b31

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2872 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix2874 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2299 = some suffix2874 := by
  have h12 : allH [] run_root_2_4 suffix2874 = some suffix2874 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2874 = some suffix2876 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2876 = some suffix2876 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2876 = some suffix2876 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2876 = some suffix2878 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2878 = some suffix2898 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2898 = some suffix2904 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2904 = some suffix2907 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix74 = some suffix2907 := by
  have h12 : allH [] run_root_2 suffix2907 = some suffix2907 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add v.v) T1_7 T2_0 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix2907 = some suffix2907 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2907 = some suffix2911 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_0 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix2911 = some suffix2912 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix2912 = some suffix2916 := by decide +kernel

private theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.l suffix2917 = some suffix2928 := by decide +kernel

private theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.r suffix2928 = some suffix2946 := by decide +kernel

private theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.l suffix2946 = some suffix2968 := by decide +kernel

private theorem ok_root_3_3_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix2969 = some suffix3002 := by decide +kernel

private theorem ok_root_3_3_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3002 = some suffix3035 := by decide +kernel

private theorem ok_root_3_3_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3035 = some suffix3068 := by decide +kernel

private theorem ok_root_3_3_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3068 = some suffix3101 := by decide +kernel

private theorem ok_root_3_3_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3101 = some suffix3102 := by decide +kernel

private theorem ok_root_3_3_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3102 = some suffix3103 := by decide +kernel

private theorem ok_root_3_3_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3103 = some suffix3136 := by decide +kernel

private theorem ok_root_3_3_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3136 = some suffix3169 := by decide +kernel

private theorem ok_root_3_3_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3169 = some suffix3202 := by decide +kernel

private theorem ok_root_3_3_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3202 = some suffix3235 := by decide +kernel

private theorem ok_root_3_3_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3235 = some suffix3268 := by decide +kernel

private theorem ok_root_3_3_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3268 = some suffix3301 := by decide +kernel

private theorem ok_root_3_3_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3301 = some suffix3324 := by decide +kernel

private theorem ok_root_3_3_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3324 = some suffix3325 := by decide +kernel

private theorem ok_root_3_3_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3325 = some suffix3358 := by decide +kernel

private theorem ok_root_3_3_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3358 = some suffix3391 := by decide +kernel

private theorem ok_root_3_3_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3391 = some suffix3423 := by decide +kernel

private theorem ok_root_3_3_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3423 = some suffix3456 := by decide +kernel

private theorem ok_root_3_3_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3456 = some suffix3489 := by decide +kernel

private theorem ok_root_3_3_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3489 = some suffix3522 := by decide +kernel

private theorem ok_root_3_3_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3522 = some suffix3523 := by decide +kernel

private theorem ok_root_3_3_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3523 = some suffix3524 := by decide +kernel

private theorem ok_root_3_3_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3524 = some suffix3545 := by decide +kernel

private theorem ok_root_3_3_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3545 = some suffix3576 := by decide +kernel

private theorem ok_root_3_3_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3576 = some suffix3609 := by decide +kernel

private theorem ok_root_3_3_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3609 = some suffix3642 := by decide +kernel

private theorem ok_root_3_3_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3642 = some suffix3675 := by decide +kernel

private theorem ok_root_3_3_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3675 = some suffix3708 := by decide +kernel

private theorem ok_root_3_3_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3708 = some suffix3729 := by decide +kernel

private theorem ok_root_3_3_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3729 = some suffix3752 := by decide +kernel

private theorem ok_root_3_3_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3752 = some suffix3783 := by decide +kernel

private theorem ok_root_3_3_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3783 = some suffix3816 := by decide +kernel

private theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.r suffix2968 = some suffix3816 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.r suffix2969 = some suffix3816
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
            · exact ok_root_3_3_2_b3_b0
            · exact ok_root_3_3_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_3_3_2_b3_b2
            · exact ok_root_3_3_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
            · exact ok_root_3_3_2_b3_b4
            · exact ok_root_3_3_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
            · exact ok_root_3_3_2_b3_b6
            · exact ok_root_3_3_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
            · exact ok_root_3_3_2_b3_b8
            · exact ok_root_3_3_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
            · exact ok_root_3_3_2_b3_b10
            · exact ok_root_3_3_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_3_3_2_b3_b12
            · exact ok_root_3_3_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
            · exact ok_root_3_3_2_b3_b14
            · exact ok_root_3_3_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
            · exact ok_root_3_3_2_b3_b16
            · exact ok_root_3_3_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_3_3_2_b3_b18
            · exact ok_root_3_3_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_3_3_2_b3_b20
            · exact ok_root_3_3_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
            · exact ok_root_3_3_2_b3_b22
            · exact ok_root_3_3_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_3_3_2_b3_b24
            · exact ok_root_3_3_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
            · exact ok_root_3_3_2_b3_b26
            · exact ok_root_3_3_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_3_3_2_b3_b28
            · exact ok_root_3_3_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
            · exact ok_root_3_3_2_b3_b30
            · exact ok_root_3_3_2_b3_b31

private theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.l suffix3816 = some suffix3817 := by decide +kernel

private theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_2.r suffix3817 = some suffix3818 := by decide +kernel

private theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.l suffix3818 = some suffix3822 := by decide +kernel

private theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_2.r suffix3822 = some suffix3891 := by decide +kernel

private theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.l suffix3891 = some suffix3892 := by decide +kernel

private theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_2.r suffix3892 = some suffix3898 := by decide +kernel

private theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.l suffix3898 = some suffix3907 := by decide +kernel

private theorem ok_root_3_3_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3908 = some suffix3922 := by decide +kernel

private theorem ok_root_3_3_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3922 = some suffix3941 := by decide +kernel

private theorem ok_root_3_3_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3941 = some suffix3964 := by decide +kernel

private theorem ok_root_3_3_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3964 = some suffix3997 := by decide +kernel

private theorem ok_root_3_3_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3997 = some suffix3998 := by decide +kernel

private theorem ok_root_3_3_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3998 = some suffix3999 := by decide +kernel

private theorem ok_root_3_3_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3999 = some suffix4021 := by decide +kernel

private theorem ok_root_3_3_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix4021 = some suffix4052 := by decide +kernel

private theorem ok_root_3_3_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix4052 = some suffix4052 := by decide +kernel

private theorem ok_root_3_3_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix4052 = some suffix4053 := by decide +kernel

private theorem ok_root_3_3_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix4053 = some suffix4054 := by decide +kernel

private theorem ok_root_3_3_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix4054 = some suffix4055 := by decide +kernel

private theorem ok_root_3_3_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix4055 = some suffix4055 := by decide +kernel

private theorem ok_root_3_3_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix4055 = some suffix4055 := by decide +kernel

private theorem ok_root_3_3_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix4055 = some suffix4056 := by decide +kernel

private theorem ok_root_3_3_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix4056 = some suffix4057 := by decide +kernel

private theorem ok_root_3_3_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix4057 = some suffix4076 := by decide +kernel

private theorem ok_root_3_3_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix4076 = some suffix4096 := by decide +kernel

private theorem ok_root_3_3_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix4096 = some suffix4123 := by decide +kernel

private theorem ok_root_3_3_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix4123 = some suffix4156 := by decide +kernel

private theorem ok_root_3_3_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix4156 = some suffix4165 := by decide +kernel

private theorem ok_root_3_3_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix4165 = some suffix4177 := by decide +kernel

private theorem ok_root_3_3_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix4177 = some suffix4207 := by decide +kernel

private theorem ok_root_3_3_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix4207 = some suffix4240 := by decide +kernel

private theorem ok_root_3_3_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix4240 = some suffix4241 := by decide +kernel

private theorem ok_root_3_3_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix4241 = some suffix4242 := by decide +kernel

private theorem ok_root_3_3_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix4242 = some suffix4243 := by decide +kernel

private theorem ok_root_3_3_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix4243 = some suffix4244 := by decide +kernel

private theorem ok_root_3_3_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix4244 = some suffix4245 := by decide +kernel

private theorem ok_root_3_3_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix4245 = some suffix4246 := by decide +kernel

private theorem ok_root_3_3_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix4246 = some suffix4247 := by decide +kernel

private theorem ok_root_3_3_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix4247 = some suffix4258 := by decide +kernel

private theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.r suffix3907 = some suffix4258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.l T4_3.r T5_2.r suffix3908 = some suffix4258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4057)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3922)
            · exact ok_root_3_3_2_b11_b0
            · exact ok_root_3_3_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3964)
            · exact ok_root_3_3_2_b11_b2
            · exact ok_root_3_3_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_3_3_2_b11_b4
            · exact ok_root_3_3_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_3_3_2_b11_b6
            · exact ok_root_3_3_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
            · exact ok_root_3_3_2_b11_b8
            · exact ok_root_3_3_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_3_3_2_b11_b10
            · exact ok_root_3_3_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
            · exact ok_root_3_3_2_b11_b12
            · exact ok_root_3_3_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_3_2_b11_b14
            · exact ok_root_3_3_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4076)
            · exact ok_root_3_3_2_b11_b16
            · exact ok_root_3_3_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4123)
            · exact ok_root_3_3_2_b11_b18
            · exact ok_root_3_3_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_3_3_2_b11_b20
            · exact ok_root_3_3_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4207)
            · exact ok_root_3_3_2_b11_b22
            · exact ok_root_3_3_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
            · exact ok_root_3_3_2_b11_b24
            · exact ok_root_3_3_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_3_3_2_b11_b26
            · exact ok_root_3_3_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_3_3_2_b11_b28
            · exact ok_root_3_3_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_3_3_2_b11_b30
            · exact ok_root_3_3_2_b11_b31

private theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.l suffix4258 = some suffix4259 := by decide +kernel

private theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_2.r suffix4259 = some suffix4260 := by decide +kernel

private theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.l suffix4260 = some suffix4263 := by decide +kernel

private theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_2.r suffix4263 = some suffix4336 := by decide +kernel

private theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.l suffix4336 = some suffix4338 := by decide +kernel

private theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_2.r suffix4338 = some suffix4343 := by decide +kernel

private theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.l suffix4343 = some suffix4350 := by decide +kernel

private theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_2.r suffix4350 = some suffix4559 := by decide +kernel

private theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.l suffix4559 = some suffix4559 := by decide +kernel

private theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_2.r suffix4559 = some suffix4559 := by decide +kernel

private theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.l suffix4559 = some suffix4560 := by decide +kernel

private theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_2.r suffix4560 = some suffix4565 := by decide +kernel

private theorem ok_root_3_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.l suffix4565 = some suffix4566 := by decide +kernel

private theorem ok_root_3_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_2.r suffix4566 = some suffix4567 := by decide +kernel

private theorem ok_root_3_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.l suffix4567 = some suffix4568 := by decide +kernel

private theorem ok_root_3_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_2.r suffix4568 = some suffix4679 := by decide +kernel

private theorem ok_root_3_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.l suffix4679 = some suffix4680 := by decide +kernel

private theorem ok_root_3_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_2.r suffix4680 = some suffix4681 := by decide +kernel

private theorem ok_root_3_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.l suffix4681 = some suffix4682 := by decide +kernel

private theorem ok_root_3_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_2.r suffix4682 = some suffix4703 := by decide +kernel

private theorem ok_root_3_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_3.v).add T5_2.v) T1_7 T2_0 T3_3 T4_3 T5_2 suffix2916 = some suffix4703 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_3 T4_3 T5_2 suffix2917 = some suffix4703
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4336)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
            · exact ok_root_3_3_2_b0
            · exact ok_root_3_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
            · exact ok_root_3_3_2_b2
            · exact ok_root_3_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
            · exact ok_root_3_3_2_b4
            · exact ok_root_3_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3822)
            · exact ok_root_3_3_2_b6
            · exact ok_root_3_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
            · exact ok_root_3_3_2_b8
            · exact ok_root_3_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3907)
            · exact ok_root_3_3_2_b10
            · exact ok_root_3_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4259)
            · exact ok_root_3_3_2_b12
            · exact ok_root_3_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
            · exact ok_root_3_3_2_b14
            · exact ok_root_3_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_3_3_2_b16
            · exact ok_root_3_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_3_3_2_b18
            · exact ok_root_3_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
            · exact ok_root_3_3_2_b20
            · exact ok_root_3_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4560)
            · exact ok_root_3_3_2_b22
            · exact ok_root_3_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
            · exact ok_root_3_3_2_b24
            · exact ok_root_3_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4568)
            · exact ok_root_3_3_2_b26
            · exact ok_root_3_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
            · exact ok_root_3_3_2_b28
            · exact ok_root_3_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
            · exact ok_root_3_3_2_b30
            · exact ok_root_3_3_2_b31

private theorem ok_root_3_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.l suffix4704 = some suffix4705 := by decide +kernel

private theorem ok_root_3_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_3.r suffix4705 = some suffix4705 := by decide +kernel

private theorem ok_root_3_3_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.l suffix4706 = some suffix4707 := by decide +kernel

private theorem ok_root_3_3_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.r suffix4707 = some suffix4708 := by decide +kernel

private theorem ok_root_3_3_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.l suffix4708 = some suffix4741 := by decide +kernel

private theorem ok_root_3_3_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.r suffix4741 = some suffix4774 := by decide +kernel

private theorem ok_root_3_3_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.l suffix4774 = some suffix4775 := by decide +kernel

private theorem ok_root_3_3_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.r suffix4775 = some suffix4776 := by decide +kernel

private theorem ok_root_3_3_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_3.l.l suffix4776 = some suffix4809 := by decide +kernel

private theorem ok_root_3_3_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_3.l.r suffix4809 = some suffix4810 := by decide +kernel

private theorem ok_root_3_3_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_3.l.l suffix4810 = some suffix4811 := by decide +kernel

private theorem ok_root_3_3_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_3.l.r suffix4811 = some suffix4812 := by decide +kernel

private theorem ok_root_3_3_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_3.l.l suffix4812 = some suffix4845 := by decide +kernel

private theorem ok_root_3_3_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_3.l.r suffix4845 = some suffix4846 := by decide +kernel

private theorem ok_root_3_3_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_3.l.l suffix4846 = some suffix4847 := by decide +kernel

private theorem ok_root_3_3_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_3.l.r suffix4847 = some suffix4848 := by decide +kernel

private theorem ok_root_3_3_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_3.l.l suffix4848 = some suffix4881 := by decide +kernel

private theorem ok_root_3_3_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_3.l.r suffix4881 = some suffix4882 := by decide +kernel

private theorem ok_root_3_3_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.l suffix4882 = some suffix4883 := by decide +kernel

private theorem ok_root_3_3_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_3.l.r suffix4883 = some suffix4884 := by decide +kernel

private theorem ok_root_3_3_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.l suffix4884 = some suffix4917 := by decide +kernel

private theorem ok_root_3_3_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_3.l.r suffix4917 = some suffix4918 := by decide +kernel

private theorem ok_root_3_3_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.l suffix4918 = some suffix4919 := by decide +kernel

private theorem ok_root_3_3_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_3.l.r suffix4919 = some suffix4919 := by decide +kernel

private theorem ok_root_3_3_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_3.l.l suffix4919 = some suffix4950 := by decide +kernel

private theorem ok_root_3_3_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_3.l.r suffix4950 = some suffix4951 := by decide +kernel

private theorem ok_root_3_3_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_3.l.l suffix4951 = some suffix4952 := by decide +kernel

private theorem ok_root_3_3_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_3.l.r suffix4952 = some suffix4953 := by decide +kernel

private theorem ok_root_3_3_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_3.l.l suffix4953 = some suffix4986 := by decide +kernel

private theorem ok_root_3_3_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_3.l.r suffix4986 = some suffix4987 := by decide +kernel

private theorem ok_root_3_3_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_3.l.l suffix4987 = some suffix4988 := by decide +kernel

private theorem ok_root_3_3_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_3.l.r suffix4988 = some suffix4989 := by decide +kernel

private theorem ok_root_3_3_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_3.l.l suffix4989 = some suffix5022 := by decide +kernel

private theorem ok_root_3_3_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_3.l.r suffix5022 = some suffix5023 := by decide +kernel

private theorem ok_root_3_3_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_3.l suffix4705 = some suffix5023 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_3.r T5_3.l suffix4706 = some suffix5023
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4707)
            · exact ok_root_3_3_3_b2_b0
            · exact ok_root_3_3_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4741)
            · exact ok_root_3_3_3_b2_b2
            · exact ok_root_3_3_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
            · exact ok_root_3_3_3_b2_b4
            · exact ok_root_3_3_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
            · exact ok_root_3_3_3_b2_b6
            · exact ok_root_3_3_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
            · exact ok_root_3_3_3_b2_b8
            · exact ok_root_3_3_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4845)
            · exact ok_root_3_3_3_b2_b10
            · exact ok_root_3_3_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_3_3_3_b2_b12
            · exact ok_root_3_3_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
            · exact ok_root_3_3_3_b2_b14
            · exact ok_root_3_3_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
            · exact ok_root_3_3_3_b2_b16
            · exact ok_root_3_3_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4917)
            · exact ok_root_3_3_3_b2_b18
            · exact ok_root_3_3_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_3_3_3_b2_b20
            · exact ok_root_3_3_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
            · exact ok_root_3_3_3_b2_b22
            · exact ok_root_3_3_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
            · exact ok_root_3_3_3_b2_b24
            · exact ok_root_3_3_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4986)
            · exact ok_root_3_3_3_b2_b26
            · exact ok_root_3_3_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4988)
            · exact ok_root_3_3_3_b2_b28
            · exact ok_root_3_3_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
            · exact ok_root_3_3_3_b2_b30
            · exact ok_root_3_3_3_b2_b31

private theorem ok_root_3_3_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_3.r suffix5023 = some suffix5032 := by decide +kernel

private theorem ok_root_3_3_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_3.l suffix5032 = some suffix5032 := by decide +kernel

private theorem ok_root_3_3_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.r T4_3.l T5_3.r suffix5032 = some suffix5032 := by decide +kernel

private theorem ok_root_3_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_3.l suffix5032 = some suffix5068 := by decide +kernel

private theorem ok_root_3_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.r T4_3.r T5_3.r suffix5068 = some suffix5069 := by decide +kernel

private theorem ok_root_3_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_3.l suffix5069 = some suffix5070 := by decide +kernel

private theorem ok_root_3_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.l T4_3.l T5_3.r suffix5070 = some suffix5070 := by decide +kernel

private theorem ok_root_3_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_3.l suffix5070 = some suffix5193 := by decide +kernel

private theorem ok_root_3_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.l T4_3.r T5_3.r suffix5193 = some suffix5194 := by decide +kernel

private theorem ok_root_3_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_3.l suffix5194 = some suffix5194 := by decide +kernel

private theorem ok_root_3_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.r T4_3.l T5_3.r suffix5194 = some suffix5194 := by decide +kernel

private theorem ok_root_3_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_3.l suffix5194 = some suffix5227 := by decide +kernel

private theorem ok_root_3_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.r T4_3.r T5_3.r suffix5227 = some suffix5228 := by decide +kernel

private theorem ok_root_3_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_3.l suffix5228 = some suffix5229 := by decide +kernel

private theorem ok_root_3_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.l T4_3.l T5_3.r suffix5229 = some suffix5229 := by decide +kernel

private theorem ok_root_3_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_3.l suffix5229 = some suffix5273 := by decide +kernel

private theorem ok_root_3_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.l T4_3.r T5_3.r suffix5273 = some suffix5274 := by decide +kernel

private theorem ok_root_3_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_3.l suffix5274 = some suffix5274 := by decide +kernel

private theorem ok_root_3_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.r T4_3.l T5_3.r suffix5274 = some suffix5274 := by decide +kernel

private theorem ok_root_3_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_3.l suffix5274 = some suffix5278 := by decide +kernel

private theorem ok_root_3_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.r T4_3.r T5_3.r suffix5278 = some suffix5278 := by decide +kernel

private theorem ok_root_3_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_3.l suffix5278 = some suffix5279 := by decide +kernel

private theorem ok_root_3_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.l T4_3.l T5_3.r suffix5279 = some suffix5279 := by decide +kernel

private theorem ok_root_3_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_3.l suffix5279 = some suffix5322 := by decide +kernel

private theorem ok_root_3_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.l T4_3.r T5_3.r suffix5322 = some suffix5323 := by decide +kernel

private theorem ok_root_3_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_3.l suffix5323 = some suffix5323 := by decide +kernel

private theorem ok_root_3_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.r T4_3.l T5_3.r suffix5323 = some suffix5323 := by decide +kernel

private theorem ok_root_3_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_3.l suffix5323 = some suffix5330 := by decide +kernel

private theorem ok_root_3_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.r T4_3.r T5_3.r suffix5330 = some suffix5331 := by decide +kernel

private theorem ok_root_3_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_3.v).add T5_3.v) T1_7 T2_0 T3_3 T4_3 T5_3 suffix4703 = some suffix5331 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_3 T4_3 T5_3 suffix4704 = some suffix5331
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4705)
            · exact ok_root_3_3_3_b0
            · exact ok_root_3_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_3_3_3_b2
            · exact ok_root_3_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
            · exact ok_root_3_3_3_b4
            · exact ok_root_3_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5068)
            · exact ok_root_3_3_3_b6
            · exact ok_root_3_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5070)
            · exact ok_root_3_3_3_b8
            · exact ok_root_3_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5193)
            · exact ok_root_3_3_3_b10
            · exact ok_root_3_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5194)
            · exact ok_root_3_3_3_b12
            · exact ok_root_3_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5227)
            · exact ok_root_3_3_3_b14
            · exact ok_root_3_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5229)
            · exact ok_root_3_3_3_b16
            · exact ok_root_3_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5273)
            · exact ok_root_3_3_3_b18
            · exact ok_root_3_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
            · exact ok_root_3_3_3_b20
            · exact ok_root_3_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
            · exact ok_root_3_3_3_b22
            · exact ok_root_3_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_3_3_3_b24
            · exact ok_root_3_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5322)
            · exact ok_root_3_3_3_b26
            · exact ok_root_3_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
            · exact ok_root_3_3_3_b28
            · exact ok_root_3_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5330)
            · exact ok_root_3_3_3_b30
            · exact ok_root_3_3_3_b31

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix5331 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix5332 = some suffix5332 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix5332 = some suffix5333 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2911 = some suffix5333 := by
  have h12 : allH [] run_root_3_3 suffix5333 = some suffix5333 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

private noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_4.v).add v.v) T1_7 T2_0 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix5333 = some suffix5333 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix5333 = some suffix5334 := by decide +kernel

private theorem ok_root_3_4_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_4.l T5_2.l suffix5335 = some suffix5336 := by decide +kernel

private theorem ok_root_3_4_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.l suffix5337 = some suffix5370 := by decide +kernel

private theorem ok_root_3_4_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.r suffix5370 = some suffix5403 := by decide +kernel

private theorem ok_root_3_4_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.l suffix5403 = some suffix5404 := by decide +kernel

private theorem ok_root_3_4_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.r suffix5404 = some suffix5437 := by decide +kernel

private theorem ok_root_3_4_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.l suffix5437 = some suffix5470 := by decide +kernel

private theorem ok_root_3_4_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.r suffix5470 = some suffix5503 := by decide +kernel

private theorem ok_root_3_4_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.l suffix5503 = some suffix5504 := by decide +kernel

private theorem ok_root_3_4_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.r suffix5504 = some suffix5537 := by decide +kernel

private theorem ok_root_3_4_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.l suffix5537 = some suffix5570 := by decide +kernel

private theorem ok_root_3_4_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.r suffix5570 = some suffix5603 := by decide +kernel

private theorem ok_root_3_4_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.l suffix5603 = some suffix5604 := by decide +kernel

private theorem ok_root_3_4_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.r suffix5604 = some suffix5637 := by decide +kernel

private theorem ok_root_3_4_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.l suffix5637 = some suffix5670 := by decide +kernel

private theorem ok_root_3_4_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.r suffix5670 = some suffix5703 := by decide +kernel

private theorem ok_root_3_4_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.l suffix5703 = some suffix5704 := by decide +kernel

private theorem ok_root_3_4_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_3_4_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.l suffix5737 = some suffix5768 := by decide +kernel

private theorem ok_root_3_4_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.l T5_2.r.r suffix5768 = some suffix5801 := by decide +kernel

private theorem ok_root_3_4_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.l suffix5801 = some suffix5802 := by decide +kernel

private theorem ok_root_3_4_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.r T5_2.r.r suffix5802 = some suffix5803 := by decide +kernel

private theorem ok_root_3_4_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.l suffix5803 = some suffix5804 := by decide +kernel

private theorem ok_root_3_4_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.l T5_2.r.r suffix5804 = some suffix5837 := by decide +kernel

private theorem ok_root_3_4_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.l suffix5837 = some suffix5838 := by decide +kernel

private theorem ok_root_3_4_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.r T5_2.r.r suffix5838 = some suffix5870 := by decide +kernel

private theorem ok_root_3_4_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.l suffix5870 = some suffix5901 := by decide +kernel

private theorem ok_root_3_4_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.l T5_2.r.r suffix5901 = some suffix5934 := by decide +kernel

private theorem ok_root_3_4_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.l suffix5934 = some suffix5935 := by decide +kernel

private theorem ok_root_3_4_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.r T5_2.r.r suffix5935 = some suffix5968 := by decide +kernel

private theorem ok_root_3_4_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.l suffix5968 = some suffix6001 := by decide +kernel

private theorem ok_root_3_4_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.l T5_2.r.r suffix6001 = some suffix6034 := by decide +kernel

private theorem ok_root_3_4_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.l suffix6034 = some suffix6035 := by decide +kernel

private theorem ok_root_3_4_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.r T5_2.r.r suffix6035 = some suffix6068 := by decide +kernel

private theorem ok_root_3_4_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_4.l T5_2.r suffix5336 = some suffix6068 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_4.l T5_2.r suffix5337 = some suffix6068
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5537)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
            · exact ok_root_3_4_2_b1_b0
            · exact ok_root_3_4_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_3_4_2_b1_b2
            · exact ok_root_3_4_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5470)
            · exact ok_root_3_4_2_b1_b4
            · exact ok_root_3_4_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5504)
            · exact ok_root_3_4_2_b1_b6
            · exact ok_root_3_4_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_3_4_2_b1_b8
            · exact ok_root_3_4_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5604)
            · exact ok_root_3_4_2_b1_b10
            · exact ok_root_3_4_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
            · exact ok_root_3_4_2_b1_b12
            · exact ok_root_3_4_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_3_4_2_b1_b14
            · exact ok_root_3_4_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5803)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5768)
            · exact ok_root_3_4_2_b1_b16
            · exact ok_root_3_4_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5802)
            · exact ok_root_3_4_2_b1_b18
            · exact ok_root_3_4_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
            · exact ok_root_3_4_2_b1_b20
            · exact ok_root_3_4_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_3_4_2_b1_b22
            · exact ok_root_3_4_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5901)
            · exact ok_root_3_4_2_b1_b24
            · exact ok_root_3_4_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5935)
            · exact ok_root_3_4_2_b1_b26
            · exact ok_root_3_4_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6001)
            · exact ok_root_3_4_2_b1_b28
            · exact ok_root_3_4_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
            · exact ok_root_3_4_2_b1_b30
            · exact ok_root_3_4_2_b1_b31

private theorem ok_root_3_4_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_4.r T5_2.l suffix6068 = some suffix6069 := by decide +kernel

private theorem ok_root_3_4_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_4.r T5_2.r suffix6069 = some suffix6113 := by decide +kernel

private theorem ok_root_3_4_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_4.l T5_2.l suffix6113 = some suffix6114 := by decide +kernel

private theorem ok_root_3_4_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.l T5_2.r.l suffix6115 = some suffix6116 := by decide +kernel

private theorem ok_root_3_4_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.l T5_2.r.r suffix6116 = some suffix6149 := by decide +kernel

private theorem ok_root_3_4_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.r T5_2.r.l suffix6149 = some suffix6150 := by decide +kernel

private theorem ok_root_3_4_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.r T5_2.r.r suffix6150 = some suffix6181 := by decide +kernel

private theorem ok_root_3_4_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.l T5_2.r.l suffix6181 = some suffix6182 := by decide +kernel

private theorem ok_root_3_4_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.l T5_2.r.r suffix6182 = some suffix6183 := by decide +kernel

private theorem ok_root_3_4_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.r T5_2.r.l suffix6183 = some suffix6183 := by decide +kernel

private theorem ok_root_3_4_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.r T5_2.r.r suffix6183 = some suffix6184 := by decide +kernel

private theorem ok_root_3_4_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.l T5_2.r.l suffix6184 = some suffix6205 := by decide +kernel

private theorem ok_root_3_4_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.l T5_2.r.r suffix6205 = some suffix6238 := by decide +kernel

private theorem ok_root_3_4_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.r T5_2.r.l suffix6238 = some suffix6239 := by decide +kernel

private theorem ok_root_3_4_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.r T5_2.r.r suffix6239 = some suffix6272 := by decide +kernel

private theorem ok_root_3_4_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.l T5_2.r.l suffix6272 = some suffix6273 := by decide +kernel

private theorem ok_root_3_4_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.l T5_2.r.r suffix6273 = some suffix6274 := by decide +kernel

private theorem ok_root_3_4_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.r T5_2.r.l suffix6274 = some suffix6275 := by decide +kernel

private theorem ok_root_3_4_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.r T5_2.r.r suffix6275 = some suffix6292 := by decide +kernel

private theorem ok_root_3_4_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.l T5_2.r.l suffix6292 = some suffix6293 := by decide +kernel

private theorem ok_root_3_4_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.l T5_2.r.r suffix6293 = some suffix6311 := by decide +kernel

private theorem ok_root_3_4_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.r T5_2.r.l suffix6311 = some suffix6312 := by decide +kernel

private theorem ok_root_3_4_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.r T5_2.r.r suffix6312 = some suffix6335 := by decide +kernel

private theorem ok_root_3_4_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.l T5_2.r.l suffix6335 = some suffix6335 := by decide +kernel

private theorem ok_root_3_4_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.l T5_2.r.r suffix6335 = some suffix6336 := by decide +kernel

private theorem ok_root_3_4_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.r T5_2.r.l suffix6336 = some suffix6336 := by decide +kernel

private theorem ok_root_3_4_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.r T5_2.r.r suffix6336 = some suffix6337 := by decide +kernel

private theorem ok_root_3_4_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.l T5_2.r.l suffix6337 = some suffix6338 := by decide +kernel

private theorem ok_root_3_4_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.l T5_2.r.r suffix6338 = some suffix6370 := by decide +kernel

private theorem ok_root_3_4_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.r T5_2.r.l suffix6370 = some suffix6371 := by decide +kernel

private theorem ok_root_3_4_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.r T5_2.r.r suffix6371 = some suffix6404 := by decide +kernel

private theorem ok_root_3_4_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.l T5_2.r.l suffix6404 = some suffix6405 := by decide +kernel

private theorem ok_root_3_4_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.l T5_2.r.r suffix6405 = some suffix6415 := by decide +kernel

private theorem ok_root_3_4_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.r T5_2.r.l suffix6415 = some suffix6416 := by decide +kernel

private theorem ok_root_3_4_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.r T5_2.r.r suffix6416 = some suffix6432 := by decide +kernel

private theorem ok_root_3_4_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_4.l T5_2.r suffix6114 = some suffix6432 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.r T4_4.l T5_2.r suffix6115 = some suffix6432
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6292)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6184)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6116)
            · exact ok_root_3_4_2_b5_b0
            · exact ok_root_3_4_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6150)
            · exact ok_root_3_4_2_b5_b2
            · exact ok_root_3_4_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6182)
            · exact ok_root_3_4_2_b5_b4
            · exact ok_root_3_4_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6183)
            · exact ok_root_3_4_2_b5_b6
            · exact ok_root_3_4_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6205)
            · exact ok_root_3_4_2_b5_b8
            · exact ok_root_3_4_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6239)
            · exact ok_root_3_4_2_b5_b10
            · exact ok_root_3_4_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6273)
            · exact ok_root_3_4_2_b5_b12
            · exact ok_root_3_4_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
            · exact ok_root_3_4_2_b5_b14
            · exact ok_root_3_4_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6337)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6293)
            · exact ok_root_3_4_2_b5_b16
            · exact ok_root_3_4_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_3_4_2_b5_b18
            · exact ok_root_3_4_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6335)
            · exact ok_root_3_4_2_b5_b20
            · exact ok_root_3_4_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6336)
            · exact ok_root_3_4_2_b5_b22
            · exact ok_root_3_4_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6370)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6338)
            · exact ok_root_3_4_2_b5_b24
            · exact ok_root_3_4_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6371)
            · exact ok_root_3_4_2_b5_b26
            · exact ok_root_3_4_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6405)
            · exact ok_root_3_4_2_b5_b28
            · exact ok_root_3_4_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
            · exact ok_root_3_4_2_b5_b30
            · exact ok_root_3_4_2_b5_b31

private theorem ok_root_3_4_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.r T4_4.r T5_2.l suffix6432 = some suffix6432 := by decide +kernel

private theorem ok_root_3_4_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.r T4_4.r T5_2.r suffix6432 = some suffix6473 := by decide +kernel

private theorem ok_root_3_4_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_4.l T5_2.l suffix6473 = some suffix6474 := by decide +kernel

private theorem ok_root_3_4_2_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.l T5_2.r.l suffix6475 = some suffix6492 := by decide +kernel

private theorem ok_root_3_4_2_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.l T5_2.r.r suffix6492 = some suffix6524 := by decide +kernel

private theorem ok_root_3_4_2_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.r T5_2.r.l suffix6524 = some suffix6525 := by decide +kernel

private theorem ok_root_3_4_2_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.r T5_2.r.r suffix6525 = some suffix6526 := by decide +kernel

private theorem ok_root_3_4_2_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.l T5_2.r.l suffix6526 = some suffix6549 := by decide +kernel

private theorem ok_root_3_4_2_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.l T5_2.r.r suffix6549 = some suffix6582 := by decide +kernel

private theorem ok_root_3_4_2_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.r T5_2.r.l suffix6582 = some suffix6583 := by decide +kernel

private theorem ok_root_3_4_2_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.r T5_2.r.r suffix6583 = some suffix6615 := by decide +kernel

private theorem ok_root_3_4_2_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.l T5_2.r.l suffix6615 = some suffix6616 := by decide +kernel

private theorem ok_root_3_4_2_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.l T5_2.r.r suffix6616 = some suffix6617 := by decide +kernel

private theorem ok_root_3_4_2_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.r T5_2.r.l suffix6617 = some suffix6617 := by decide +kernel

private theorem ok_root_3_4_2_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.r T5_2.r.r suffix6617 = some suffix6618 := by decide +kernel

private theorem ok_root_3_4_2_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.l T5_2.r.l suffix6618 = some suffix6619 := by decide +kernel

private theorem ok_root_3_4_2_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.l T5_2.r.r suffix6619 = some suffix6632 := by decide +kernel

private theorem ok_root_3_4_2_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.r T5_2.r.l suffix6632 = some suffix6633 := by decide +kernel

private theorem ok_root_3_4_2_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.r T5_2.r.r suffix6633 = some suffix6639 := by decide +kernel

private theorem ok_root_3_4_2_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.l T5_2.r.l suffix6639 = some suffix6658 := by decide +kernel

private theorem ok_root_3_4_2_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.l T5_2.r.r suffix6658 = some suffix6691 := by decide +kernel

private theorem ok_root_3_4_2_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.r T5_2.r.l suffix6691 = some suffix6692 := by decide +kernel

private theorem ok_root_3_4_2_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.r T5_2.r.r suffix6692 = some suffix6715 := by decide +kernel

private theorem ok_root_3_4_2_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.l T5_2.r.l suffix6715 = some suffix6743 := by decide +kernel

private theorem ok_root_3_4_2_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.l T5_2.r.r suffix6743 = some suffix6776 := by decide +kernel

private theorem ok_root_3_4_2_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.r T5_2.r.l suffix6776 = some suffix6777 := by decide +kernel

private theorem ok_root_3_4_2_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.r T5_2.r.r suffix6777 = some suffix6810 := by decide +kernel

private theorem ok_root_3_4_2_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.l T5_2.r.l suffix6810 = some suffix6811 := by decide +kernel

private theorem ok_root_3_4_2_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.l T5_2.r.r suffix6811 = some suffix6818 := by decide +kernel

private theorem ok_root_3_4_2_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.r T5_2.r.l suffix6818 = some suffix6818 := by decide +kernel

private theorem ok_root_3_4_2_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.r T5_2.r.r suffix6818 = some suffix6819 := by decide +kernel

private theorem ok_root_3_4_2_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.l T5_2.r.l suffix6819 = some suffix6820 := by decide +kernel

private theorem ok_root_3_4_2_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.l T5_2.r.r suffix6820 = some suffix6840 := by decide +kernel

private theorem ok_root_3_4_2_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.r T5_2.r.l suffix6840 = some suffix6841 := by decide +kernel

private theorem ok_root_3_4_2_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.r T5_2.r.r suffix6841 = some suffix6858 := by decide +kernel

private theorem ok_root_3_4_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_4.l T5_2.r suffix6474 = some suffix6858 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.l T4_4.l T5_2.r suffix6475 = some suffix6858
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6639)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6615)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_3_4_2_b9_b0
            · exact ok_root_3_4_2_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
            · exact ok_root_3_4_2_b9_b2
            · exact ok_root_3_4_2_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6549)
            · exact ok_root_3_4_2_b9_b4
            · exact ok_root_3_4_2_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
            · exact ok_root_3_4_2_b9_b6
            · exact ok_root_3_4_2_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6618)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6616)
            · exact ok_root_3_4_2_b9_b8
            · exact ok_root_3_4_2_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6617)
            · exact ok_root_3_4_2_b9_b10
            · exact ok_root_3_4_2_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6619)
            · exact ok_root_3_4_2_b9_b12
            · exact ok_root_3_4_2_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6633)
            · exact ok_root_3_4_2_b9_b14
            · exact ok_root_3_4_2_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6715)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6658)
            · exact ok_root_3_4_2_b9_b16
            · exact ok_root_3_4_2_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_3_4_2_b9_b18
            · exact ok_root_3_4_2_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
            · exact ok_root_3_4_2_b9_b20
            · exact ok_root_3_4_2_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
            · exact ok_root_3_4_2_b9_b22
            · exact ok_root_3_4_2_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
            · exact ok_root_3_4_2_b9_b24
            · exact ok_root_3_4_2_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
            · exact ok_root_3_4_2_b9_b26
            · exact ok_root_3_4_2_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
            · exact ok_root_3_4_2_b9_b28
            · exact ok_root_3_4_2_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6841)
            · exact ok_root_3_4_2_b9_b30
            · exact ok_root_3_4_2_b9_b31

private theorem ok_root_3_4_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.l T4_4.r T5_2.l suffix6858 = some suffix6858 := by decide +kernel

private theorem ok_root_3_4_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.l T4_4.r T5_2.r suffix6858 = some suffix6869 := by decide +kernel

private theorem ok_root_3_4_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_4.l T5_2.l suffix6869 = some suffix6870 := by decide +kernel

private theorem ok_root_3_4_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.l T5_2.r.l suffix6871 = some suffix6882 := by decide +kernel

private theorem ok_root_3_4_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.l T5_2.r.r suffix6882 = some suffix6914 := by decide +kernel

private theorem ok_root_3_4_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.r T5_2.r.l suffix6914 = some suffix6915 := by decide +kernel

private theorem ok_root_3_4_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.r T5_2.r.r suffix6915 = some suffix6948 := by decide +kernel

private theorem ok_root_3_4_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.l T5_2.r.l suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_3_4_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.l T5_2.r.r suffix6949 = some suffix6956 := by decide +kernel

private theorem ok_root_3_4_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.r T5_2.r.l suffix6956 = some suffix6957 := by decide +kernel

private theorem ok_root_3_4_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.r T5_2.r.r suffix6957 = some suffix6973 := by decide +kernel

private theorem ok_root_3_4_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.l T5_2.r.l suffix6973 = some suffix6974 := by decide +kernel

private theorem ok_root_3_4_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.l T5_2.r.r suffix6974 = some suffix6983 := by decide +kernel

private theorem ok_root_3_4_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.r T5_2.r.l suffix6983 = some suffix6984 := by decide +kernel

private theorem ok_root_3_4_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.r T5_2.r.r suffix6984 = some suffix6995 := by decide +kernel

private theorem ok_root_3_4_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.l T5_2.r.l suffix6995 = some suffix6995 := by decide +kernel

private theorem ok_root_3_4_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.l T5_2.r.r suffix6995 = some suffix6996 := by decide +kernel

private theorem ok_root_3_4_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.r T5_2.r.l suffix6996 = some suffix6996 := by decide +kernel

private theorem ok_root_3_4_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.r T5_2.r.r suffix6996 = some suffix6997 := by decide +kernel

private theorem ok_root_3_4_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.l T5_2.r.l suffix6997 = some suffix7017 := by decide +kernel

private theorem ok_root_3_4_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.l T5_2.r.r suffix7017 = some suffix7050 := by decide +kernel

private theorem ok_root_3_4_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.r T5_2.r.l suffix7050 = some suffix7051 := by decide +kernel

private theorem ok_root_3_4_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.r T5_2.r.r suffix7051 = some suffix7084 := by decide +kernel

private theorem ok_root_3_4_2_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.l T5_2.r.l suffix7084 = some suffix7085 := by decide +kernel

private theorem ok_root_3_4_2_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.l T5_2.r.r suffix7085 = some suffix7100 := by decide +kernel

private theorem ok_root_3_4_2_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.r T5_2.r.l suffix7100 = some suffix7101 := by decide +kernel

private theorem ok_root_3_4_2_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.r T5_2.r.r suffix7101 = some suffix7126 := by decide +kernel

private theorem ok_root_3_4_2_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.l T5_2.r.l suffix7126 = some suffix7127 := by decide +kernel

private theorem ok_root_3_4_2_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.l T5_2.r.r suffix7127 = some suffix7149 := by decide +kernel

private theorem ok_root_3_4_2_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.r T5_2.r.l suffix7149 = some suffix7150 := by decide +kernel

private theorem ok_root_3_4_2_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.r T5_2.r.r suffix7150 = some suffix7175 := by decide +kernel

private theorem ok_root_3_4_2_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.l T5_2.r.l suffix7175 = some suffix7176 := by decide +kernel

private theorem ok_root_3_4_2_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.l T5_2.r.r suffix7176 = some suffix7177 := by decide +kernel

private theorem ok_root_3_4_2_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.r T5_2.r.l suffix7177 = some suffix7178 := by decide +kernel

private theorem ok_root_3_4_2_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.r T5_2.r.r suffix7178 = some suffix7179 := by decide +kernel

private theorem ok_root_3_4_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_4.l T5_2.r suffix6870 = some suffix7179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.r T4_4.l T5_2.r suffix6871 = some suffix7179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6882)
            · exact ok_root_3_4_2_b13_b0
            · exact ok_root_3_4_2_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
            · exact ok_root_3_4_2_b13_b2
            · exact ok_root_3_4_2_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
            · exact ok_root_3_4_2_b13_b4
            · exact ok_root_3_4_2_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6957)
            · exact ok_root_3_4_2_b13_b6
            · exact ok_root_3_4_2_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6974)
            · exact ok_root_3_4_2_b13_b8
            · exact ok_root_3_4_2_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6984)
            · exact ok_root_3_4_2_b13_b10
            · exact ok_root_3_4_2_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
            · exact ok_root_3_4_2_b13_b12
            · exact ok_root_3_4_2_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_3_4_2_b13_b14
            · exact ok_root_3_4_2_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7017)
            · exact ok_root_3_4_2_b13_b16
            · exact ok_root_3_4_2_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7051)
            · exact ok_root_3_4_2_b13_b18
            · exact ok_root_3_4_2_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7085)
            · exact ok_root_3_4_2_b13_b20
            · exact ok_root_3_4_2_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7101)
            · exact ok_root_3_4_2_b13_b22
            · exact ok_root_3_4_2_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7127)
            · exact ok_root_3_4_2_b13_b24
            · exact ok_root_3_4_2_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7150)
            · exact ok_root_3_4_2_b13_b26
            · exact ok_root_3_4_2_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_3_4_2_b13_b28
            · exact ok_root_3_4_2_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7178)
            · exact ok_root_3_4_2_b13_b30
            · exact ok_root_3_4_2_b13_b31

private theorem ok_root_3_4_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_7.l T2_0.r T3_3.r T4_4.r T5_2.l suffix7179 = some suffix7180 := by decide +kernel

private theorem ok_root_3_4_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_7.l T2_0.r T3_3.r T4_4.r T5_2.r suffix7180 = some suffix7250 := by decide +kernel

private theorem ok_root_3_4_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_4.l T5_2.l suffix7250 = some suffix7251 := by decide +kernel

private theorem ok_root_3_4_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_4.l T5_2.r suffix7251 = some suffix7339 := by decide +kernel

private theorem ok_root_3_4_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.l T4_4.r T5_2.l suffix7339 = some suffix7339 := by decide +kernel

private theorem ok_root_3_4_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.l T4_4.r T5_2.r suffix7339 = some suffix7340 := by decide +kernel

private theorem ok_root_3_4_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_4.l T5_2.l suffix7340 = some suffix7341 := by decide +kernel

private theorem ok_root_3_4_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_4.l T5_2.r suffix7341 = some suffix7363 := by decide +kernel

private theorem ok_root_3_4_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_7.r T2_0.l T3_3.r T4_4.r T5_2.l suffix7363 = some suffix7363 := by decide +kernel

private theorem ok_root_3_4_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_7.r T2_0.l T3_3.r T4_4.r T5_2.r suffix7363 = some suffix7367 := by decide +kernel

private theorem ok_root_3_4_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_4.l T5_2.l suffix7367 = some suffix7368 := by decide +kernel

private theorem ok_root_3_4_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_4.l T5_2.r suffix7368 = some suffix7486 := by decide +kernel

private theorem ok_root_3_4_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.l T4_4.r T5_2.l suffix7486 = some suffix7486 := by decide +kernel

private theorem ok_root_3_4_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.l T4_4.r T5_2.r suffix7486 = some suffix7487 := by decide +kernel

private theorem ok_root_3_4_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_4.l T5_2.l suffix7487 = some suffix7488 := by decide +kernel

private theorem ok_root_3_4_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_4.l T5_2.r suffix7488 = some suffix7610 := by decide +kernel

private theorem ok_root_3_4_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_7.r T2_0.r T3_3.r T4_4.r T5_2.l suffix7610 = some suffix7611 := by decide +kernel

private theorem ok_root_3_4_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_7.r T2_0.r T3_3.r T4_4.r T5_2.r suffix7611 = some suffix7624 := by decide +kernel

private theorem ok_root_3_4_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_4.v).add T5_2.v) T1_7 T2_0 T3_3 T4_4 T5_2 suffix5334 = some suffix7624 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_3 T4_4 T5_2 suffix5335 = some suffix7624
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7250)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6473)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_3_4_2_b0
            · exact ok_root_3_4_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6069)
            · exact ok_root_3_4_2_b2
            · exact ok_root_3_4_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6114)
            · exact ok_root_3_4_2_b4
            · exact ok_root_3_4_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_3_4_2_b6
            · exact ok_root_3_4_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6869)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6474)
            · exact ok_root_3_4_2_b8
            · exact ok_root_3_4_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
            · exact ok_root_3_4_2_b10
            · exact ok_root_3_4_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
            · exact ok_root_3_4_2_b12
            · exact ok_root_3_4_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7180)
            · exact ok_root_3_4_2_b14
            · exact ok_root_3_4_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7251)
            · exact ok_root_3_4_2_b16
            · exact ok_root_3_4_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
            · exact ok_root_3_4_2_b18
            · exact ok_root_3_4_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7341)
            · exact ok_root_3_4_2_b20
            · exact ok_root_3_4_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_3_4_2_b22
            · exact ok_root_3_4_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7487)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
            · exact ok_root_3_4_2_b24
            · exact ok_root_3_4_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7486)
            · exact ok_root_3_4_2_b26
            · exact ok_root_3_4_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7488)
            · exact ok_root_3_4_2_b28
            · exact ok_root_3_4_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7611)
            · exact ok_root_3_4_2_b30
            · exact ok_root_3_4_2_b31

private theorem ok_root_3_4_3_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.l suffix7626 = some suffix7659 := by decide +kernel

private theorem ok_root_3_4_3_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.r suffix7659 = some suffix7692 := by decide +kernel

private theorem ok_root_3_4_3_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.l suffix7692 = some suffix7725 := by decide +kernel

private theorem ok_root_3_4_3_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.r suffix7725 = some suffix7758 := by decide +kernel

private theorem ok_root_3_4_3_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.l suffix7758 = some suffix7791 := by decide +kernel

private theorem ok_root_3_4_3_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.r suffix7791 = some suffix7824 := by decide +kernel

private theorem ok_root_3_4_3_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.l suffix7824 = some suffix7857 := by decide +kernel

private theorem ok_root_3_4_3_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.r suffix7857 = some suffix7890 := by decide +kernel

private theorem ok_root_3_4_3_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.l suffix7890 = some suffix7923 := by decide +kernel

private theorem ok_root_3_4_3_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.r suffix7923 = some suffix7956 := by decide +kernel

private theorem ok_root_3_4_3_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.l suffix7956 = some suffix7989 := by decide +kernel

private theorem ok_root_3_4_3_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.r suffix7989 = some suffix8022 := by decide +kernel

private theorem ok_root_3_4_3_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.l suffix8022 = some suffix8055 := by decide +kernel

private theorem ok_root_3_4_3_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.r suffix8055 = some suffix8088 := by decide +kernel

private theorem ok_root_3_4_3_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.l suffix8088 = some suffix8121 := by decide +kernel

private theorem ok_root_3_4_3_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.r suffix8121 = some suffix8154 := by decide +kernel

private theorem ok_root_3_4_3_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.l suffix8154 = some suffix8187 := by decide +kernel

private theorem ok_root_3_4_3_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.l T5_3.l.r suffix8187 = some suffix8188 := by decide +kernel

private theorem ok_root_3_4_3_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.l suffix8188 = some suffix8221 := by decide +kernel

private theorem ok_root_3_4_3_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.l.r T5_3.l.r suffix8221 = some suffix8222 := by decide +kernel

private theorem ok_root_3_4_3_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.l suffix8222 = some suffix8255 := by decide +kernel

private theorem ok_root_3_4_3_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.l T5_3.l.r suffix8255 = some suffix8256 := by decide +kernel

private theorem ok_root_3_4_3_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.l suffix8256 = some suffix8289 := by decide +kernel

private theorem ok_root_3_4_3_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.l.r T5_3.l.r suffix8289 = some suffix8322 := by decide +kernel

private theorem ok_root_3_4_3_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.l suffix8322 = some suffix8355 := by decide +kernel

private theorem ok_root_3_4_3_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.l T5_3.l.r suffix8355 = some suffix8356 := by decide +kernel

private theorem ok_root_3_4_3_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.l suffix8356 = some suffix8389 := by decide +kernel

private theorem ok_root_3_4_3_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.l.r T5_3.l.r suffix8389 = some suffix8390 := by decide +kernel

private theorem ok_root_3_4_3_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.l suffix8390 = some suffix8423 := by decide +kernel

private theorem ok_root_3_4_3_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.l T5_3.l.r suffix8423 = some suffix8424 := by decide +kernel

private theorem ok_root_3_4_3_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.l suffix8424 = some suffix8457 := by decide +kernel

private theorem ok_root_3_4_3_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.l.r T5_3.l.r suffix8457 = some suffix8490 := by decide +kernel

private theorem ok_root_3_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_4.l T5_3.l suffix7625 = some suffix8490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_4.l T5_3.l suffix7626 = some suffix8490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8154)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7890)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7659)
            · exact ok_root_3_4_3_b0_b0
            · exact ok_root_3_4_3_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7725)
            · exact ok_root_3_4_3_b0_b2
            · exact ok_root_3_4_3_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7791)
            · exact ok_root_3_4_3_b0_b4
            · exact ok_root_3_4_3_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
            · exact ok_root_3_4_3_b0_b6
            · exact ok_root_3_4_3_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7923)
            · exact ok_root_3_4_3_b0_b8
            · exact ok_root_3_4_3_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
            · exact ok_root_3_4_3_b0_b10
            · exact ok_root_3_4_3_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8055)
            · exact ok_root_3_4_3_b0_b12
            · exact ok_root_3_4_3_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8121)
            · exact ok_root_3_4_3_b0_b14
            · exact ok_root_3_4_3_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8322)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
            · exact ok_root_3_4_3_b0_b16
            · exact ok_root_3_4_3_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_3_4_3_b0_b18
            · exact ok_root_3_4_3_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8255)
            · exact ok_root_3_4_3_b0_b20
            · exact ok_root_3_4_3_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8289)
            · exact ok_root_3_4_3_b0_b22
            · exact ok_root_3_4_3_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
            · exact ok_root_3_4_3_b0_b24
            · exact ok_root_3_4_3_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_3_4_3_b0_b26
            · exact ok_root_3_4_3_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8423)
            · exact ok_root_3_4_3_b0_b28
            · exact ok_root_3_4_3_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8457)
            · exact ok_root_3_4_3_b0_b30
            · exact ok_root_3_4_3_b0_b31

private theorem ok_root_3_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_4.l T5_3.r suffix8490 = some suffix8586 := by decide +kernel

private theorem ok_root_3_4_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.l suffix8587 = some suffix8620 := by decide +kernel

private theorem ok_root_3_4_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.r suffix8620 = some suffix8653 := by decide +kernel

private theorem ok_root_3_4_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.l suffix8653 = some suffix8654 := by decide +kernel

private theorem ok_root_3_4_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.r suffix8654 = some suffix8655 := by decide +kernel

private theorem ok_root_3_4_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.l suffix8655 = some suffix8688 := by decide +kernel

private theorem ok_root_3_4_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.r suffix8688 = some suffix8721 := by decide +kernel

private theorem ok_root_3_4_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.l suffix8721 = some suffix8722 := by decide +kernel

private theorem ok_root_3_4_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.r suffix8722 = some suffix8748 := by decide +kernel

private theorem ok_root_3_4_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.l suffix8748 = some suffix8777 := by decide +kernel

private theorem ok_root_3_4_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.r suffix8777 = some suffix8807 := by decide +kernel

private theorem ok_root_3_4_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.l suffix8807 = some suffix8808 := by decide +kernel

private theorem ok_root_3_4_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.r suffix8808 = some suffix8809 := by decide +kernel

private theorem ok_root_3_4_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.l suffix8809 = some suffix8842 := by decide +kernel

private theorem ok_root_3_4_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.r suffix8842 = some suffix8875 := by decide +kernel

private theorem ok_root_3_4_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.l suffix8875 = some suffix8894 := by decide +kernel

private theorem ok_root_3_4_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.r suffix8894 = some suffix8921 := by decide +kernel

private theorem ok_root_3_4_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.l suffix8921 = some suffix8922 := by decide +kernel

private theorem ok_root_3_4_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.r.l T5_3.l.r suffix8922 = some suffix8923 := by decide +kernel

private theorem ok_root_3_4_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.l suffix8923 = some suffix8924 := by decide +kernel

private theorem ok_root_3_4_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_4.r.r T5_3.l.r suffix8924 = some suffix8925 := by decide +kernel

private theorem ok_root_3_4_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.l suffix8925 = some suffix8926 := by decide +kernel

private theorem ok_root_3_4_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.r.l T5_3.l.r suffix8926 = some suffix8927 := by decide +kernel

private theorem ok_root_3_4_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.l suffix8927 = some suffix8928 := by decide +kernel

private theorem ok_root_3_4_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_4.r.r T5_3.l.r suffix8928 = some suffix8929 := by decide +kernel

private theorem ok_root_3_4_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.l suffix8929 = some suffix8930 := by decide +kernel

private theorem ok_root_3_4_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.r.l T5_3.l.r suffix8930 = some suffix8931 := by decide +kernel

private theorem ok_root_3_4_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.l suffix8931 = some suffix8932 := by decide +kernel

private theorem ok_root_3_4_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_4.r.r T5_3.l.r suffix8932 = some suffix8933 := by decide +kernel

private theorem ok_root_3_4_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.l suffix8933 = some suffix8966 := by decide +kernel

private theorem ok_root_3_4_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.r.l T5_3.l.r suffix8966 = some suffix8999 := by decide +kernel

private theorem ok_root_3_4_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.l suffix8999 = some suffix9000 := by decide +kernel

private theorem ok_root_3_4_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_4.r.r T5_3.l.r suffix9000 = some suffix9001 := by decide +kernel

private theorem ok_root_3_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.l T4_4.r T5_3.l suffix8586 = some suffix9001 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_4.r T5_3.l suffix8587 = some suffix9001
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8921)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8620)
            · exact ok_root_3_4_3_b2_b0
            · exact ok_root_3_4_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8654)
            · exact ok_root_3_4_3_b2_b2
            · exact ok_root_3_4_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_3_4_3_b2_b4
            · exact ok_root_3_4_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8722)
            · exact ok_root_3_4_3_b2_b6
            · exact ok_root_3_4_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8777)
            · exact ok_root_3_4_3_b2_b8
            · exact ok_root_3_4_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8808)
            · exact ok_root_3_4_3_b2_b10
            · exact ok_root_3_4_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_3_4_3_b2_b12
            · exact ok_root_3_4_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8894)
            · exact ok_root_3_4_3_b2_b14
            · exact ok_root_3_4_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8929)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8925)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8922)
            · exact ok_root_3_4_3_b2_b16
            · exact ok_root_3_4_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8924)
            · exact ok_root_3_4_3_b2_b18
            · exact ok_root_3_4_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8926)
            · exact ok_root_3_4_3_b2_b20
            · exact ok_root_3_4_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8928)
            · exact ok_root_3_4_3_b2_b22
            · exact ok_root_3_4_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8930)
            · exact ok_root_3_4_3_b2_b24
            · exact ok_root_3_4_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8932)
            · exact ok_root_3_4_3_b2_b26
            · exact ok_root_3_4_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
            · exact ok_root_3_4_3_b2_b28
            · exact ok_root_3_4_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_3_4_3_b2_b30
            · exact ok_root_3_4_3_b2_b31

private theorem ok_root_3_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.l T4_4.r T5_3.r suffix9001 = some suffix9123 := by decide +kernel

private theorem ok_root_3_4_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.l suffix9124 = some suffix9157 := by decide +kernel

private theorem ok_root_3_4_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.r suffix9157 = some suffix9183 := by decide +kernel

private theorem ok_root_3_4_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.l suffix9183 = some suffix9216 := by decide +kernel

private theorem ok_root_3_4_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.r suffix9216 = some suffix9249 := by decide +kernel

private theorem ok_root_3_4_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.l suffix9249 = some suffix9250 := by decide +kernel

private theorem ok_root_3_4_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.r suffix9250 = some suffix9251 := by decide +kernel

private theorem ok_root_3_4_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.l suffix9251 = some suffix9252 := by decide +kernel

private theorem ok_root_3_4_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.r suffix9252 = some suffix9253 := by decide +kernel

private theorem ok_root_3_4_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.l suffix9253 = some suffix9286 := by decide +kernel

private theorem ok_root_3_4_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.r suffix9286 = some suffix9316 := by decide +kernel

private theorem ok_root_3_4_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.l suffix9316 = some suffix9349 := by decide +kernel

private theorem ok_root_3_4_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.r suffix9349 = some suffix9382 := by decide +kernel

private theorem ok_root_3_4_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.l suffix9382 = some suffix9397 := by decide +kernel

private theorem ok_root_3_4_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.r suffix9397 = some suffix9398 := by decide +kernel

private theorem ok_root_3_4_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.l suffix9398 = some suffix9430 := by decide +kernel

private theorem ok_root_3_4_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.r suffix9430 = some suffix9457 := by decide +kernel

private theorem ok_root_3_4_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.l suffix9457 = some suffix9483 := by decide +kernel

private theorem ok_root_3_4_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.l T5_3.l.r suffix9483 = some suffix9484 := by decide +kernel

private theorem ok_root_3_4_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.l suffix9484 = some suffix9514 := by decide +kernel

private theorem ok_root_3_4_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.l.r T5_3.l.r suffix9514 = some suffix9515 := by decide +kernel

private theorem ok_root_3_4_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.l suffix9515 = some suffix9516 := by decide +kernel

private theorem ok_root_3_4_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.l T5_3.l.r suffix9516 = some suffix9517 := by decide +kernel

private theorem ok_root_3_4_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.l suffix9517 = some suffix9518 := by decide +kernel

private theorem ok_root_3_4_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.l.r T5_3.l.r suffix9518 = some suffix9519 := by decide +kernel

private theorem ok_root_3_4_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.l suffix9519 = some suffix9552 := by decide +kernel

private theorem ok_root_3_4_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.l T5_3.l.r suffix9552 = some suffix9553 := by decide +kernel

private theorem ok_root_3_4_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.l suffix9553 = some suffix9586 := by decide +kernel

private theorem ok_root_3_4_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.l.r T5_3.l.r suffix9586 = some suffix9619 := by decide +kernel

private theorem ok_root_3_4_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.l suffix9619 = some suffix9632 := by decide +kernel

private theorem ok_root_3_4_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.l T5_3.l.r suffix9632 = some suffix9633 := by decide +kernel

private theorem ok_root_3_4_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.l suffix9633 = some suffix9660 := by decide +kernel

private theorem ok_root_3_4_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.l.r T5_3.l.r suffix9660 = some suffix9682 := by decide +kernel

private theorem ok_root_3_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.r T4_4.l T5_3.l suffix9123 = some suffix9682 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.r T4_4.l T5_3.l suffix9124 = some suffix9682
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9457)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9157)
            · exact ok_root_3_4_3_b4_b0
            · exact ok_root_3_4_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9216)
            · exact ok_root_3_4_3_b4_b2
            · exact ok_root_3_4_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_4_3_b4_b4
            · exact ok_root_3_4_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_3_4_3_b4_b6
            · exact ok_root_3_4_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9286)
            · exact ok_root_3_4_3_b4_b8
            · exact ok_root_3_4_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9349)
            · exact ok_root_3_4_3_b4_b10
            · exact ok_root_3_4_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9397)
            · exact ok_root_3_4_3_b4_b12
            · exact ok_root_3_4_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
            · exact ok_root_3_4_3_b4_b14
            · exact ok_root_3_4_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9519)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9515)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9483)
            · exact ok_root_3_4_3_b4_b16
            · exact ok_root_3_4_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9514)
            · exact ok_root_3_4_3_b4_b18
            · exact ok_root_3_4_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9516)
            · exact ok_root_3_4_3_b4_b20
            · exact ok_root_3_4_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9518)
            · exact ok_root_3_4_3_b4_b22
            · exact ok_root_3_4_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9552)
            · exact ok_root_3_4_3_b4_b24
            · exact ok_root_3_4_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9586)
            · exact ok_root_3_4_3_b4_b26
            · exact ok_root_3_4_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9632)
            · exact ok_root_3_4_3_b4_b28
            · exact ok_root_3_4_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9660)
            · exact ok_root_3_4_3_b4_b30
            · exact ok_root_3_4_3_b4_b31

private theorem ok_root_3_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.r T4_4.l T5_3.r suffix9682 = some suffix9699 := by decide +kernel

private theorem ok_root_3_4_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.r.l T5_3.l.l suffix9700 = some suffix9733 := by decide +kernel

private theorem ok_root_3_4_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.r.l T5_3.l.r suffix9733 = some suffix9766 := by decide +kernel

private theorem ok_root_3_4_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.r.r T5_3.l.l suffix9766 = some suffix9767 := by decide +kernel

private theorem ok_root_3_4_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.l T4_4.r.r T5_3.l.r suffix9767 = some suffix9787 := by decide +kernel

private theorem ok_root_3_4_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.r.l T5_3.l.l suffix9787 = some suffix9788 := by decide +kernel

private theorem ok_root_3_4_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.r.l T5_3.l.r suffix9788 = some suffix9789 := by decide +kernel

private theorem ok_root_3_4_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.r.r T5_3.l.l suffix9789 = some suffix9790 := by decide +kernel

private theorem ok_root_3_4_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.l T3_3.r.r T4_4.r.r T5_3.l.r suffix9790 = some suffix9791 := by decide +kernel

private theorem ok_root_3_4_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.r.l T5_3.l.l suffix9791 = some suffix9824 := by decide +kernel

private theorem ok_root_3_4_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.r.l T5_3.l.r suffix9824 = some suffix9857 := by decide +kernel

private theorem ok_root_3_4_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.r.r T5_3.l.l suffix9857 = some suffix9882 := by decide +kernel

private theorem ok_root_3_4_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.l T4_4.r.r T5_3.l.r suffix9882 = some suffix9915 := by decide +kernel

private theorem ok_root_3_4_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.r.l T5_3.l.l suffix9915 = some suffix9946 := by decide +kernel

private theorem ok_root_3_4_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.r.l T5_3.l.r suffix9946 = some suffix9979 := by decide +kernel

private theorem ok_root_3_4_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.r.r T5_3.l.l suffix9979 = some suffix9980 := by decide +kernel

private theorem ok_root_3_4_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.l.r T3_3.r.r T4_4.r.r T5_3.l.r suffix9980 = some suffix10008 := by decide +kernel

private theorem ok_root_3_4_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.r.l T5_3.l.l suffix10008 = some suffix10009 := by decide +kernel

private theorem ok_root_3_4_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.r.l T5_3.l.r suffix10009 = some suffix10010 := by decide +kernel

private theorem ok_root_3_4_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.r.r T5_3.l.l suffix10010 = some suffix10011 := by decide +kernel

private theorem ok_root_3_4_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.l T4_4.r.r T5_3.l.r suffix10011 = some suffix10012 := by decide +kernel

private theorem ok_root_3_4_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.r.l T5_3.l.l suffix10012 = some suffix10013 := by decide +kernel

private theorem ok_root_3_4_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.r.l T5_3.l.r suffix10013 = some suffix10014 := by decide +kernel

private theorem ok_root_3_4_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.r.r T5_3.l.l suffix10014 = some suffix10015 := by decide +kernel

private theorem ok_root_3_4_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.l T3_3.r.r T4_4.r.r T5_3.l.r suffix10015 = some suffix10016 := by decide +kernel

private theorem ok_root_3_4_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.r.l T5_3.l.l suffix10016 = some suffix10049 := by decide +kernel

private theorem ok_root_3_4_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.r.l T5_3.l.r suffix10049 = some suffix10082 := by decide +kernel

private theorem ok_root_3_4_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.r.r T5_3.l.l suffix10082 = some suffix10083 := by decide +kernel

private theorem ok_root_3_4_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.l T4_4.r.r T5_3.l.r suffix10083 = some suffix10084 := by decide +kernel

private theorem ok_root_3_4_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.r.l T5_3.l.l suffix10084 = some suffix10110 := by decide +kernel

private theorem ok_root_3_4_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.r.l T5_3.l.r suffix10110 = some suffix10140 := by decide +kernel

private theorem ok_root_3_4_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.r.r T5_3.l.l suffix10140 = some suffix10141 := by decide +kernel

private theorem ok_root_3_4_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.l.r T3_3.r.r T4_4.r.r T5_3.l.r suffix10141 = some suffix10159 := by decide +kernel

private theorem ok_root_3_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_3.r T4_4.r T5_3.l suffix9699 = some suffix10159 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.r T4_4.r T5_3.l suffix9700 = some suffix10159
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10008)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9791)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9766)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9733)
            · exact ok_root_3_4_3_b6_b0
            · exact ok_root_3_4_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9767)
            · exact ok_root_3_4_3_b6_b2
            · exact ok_root_3_4_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9788)
            · exact ok_root_3_4_3_b6_b4
            · exact ok_root_3_4_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9790)
            · exact ok_root_3_4_3_b6_b6
            · exact ok_root_3_4_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9824)
            · exact ok_root_3_4_3_b6_b8
            · exact ok_root_3_4_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_3_4_3_b6_b10
            · exact ok_root_3_4_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9946)
            · exact ok_root_3_4_3_b6_b12
            · exact ok_root_3_4_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9980)
            · exact ok_root_3_4_3_b6_b14
            · exact ok_root_3_4_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10016)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
            · exact ok_root_3_4_3_b6_b16
            · exact ok_root_3_4_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10011)
            · exact ok_root_3_4_3_b6_b18
            · exact ok_root_3_4_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10013)
            · exact ok_root_3_4_3_b6_b20
            · exact ok_root_3_4_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10015)
            · exact ok_root_3_4_3_b6_b22
            · exact ok_root_3_4_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10049)
            · exact ok_root_3_4_3_b6_b24
            · exact ok_root_3_4_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10083)
            · exact ok_root_3_4_3_b6_b26
            · exact ok_root_3_4_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10110)
            · exact ok_root_3_4_3_b6_b28
            · exact ok_root_3_4_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_3_4_3_b6_b30
            · exact ok_root_3_4_3_b6_b31

private theorem ok_root_3_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_3.r T4_4.r T5_3.r suffix10159 = some suffix10295 := by decide +kernel

private theorem ok_root_3_4_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix10296 = some suffix10329 := by decide +kernel

private theorem ok_root_3_4_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix10329 = some suffix10330 := by decide +kernel

private theorem ok_root_3_4_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix10330 = some suffix10359 := by decide +kernel

private theorem ok_root_3_4_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix10359 = some suffix10360 := by decide +kernel

private theorem ok_root_3_4_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix10360 = some suffix10393 := by decide +kernel

private theorem ok_root_3_4_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix10393 = some suffix10394 := by decide +kernel

private theorem ok_root_3_4_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix10394 = some suffix10427 := by decide +kernel

private theorem ok_root_3_4_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix10427 = some suffix10460 := by decide +kernel

private theorem ok_root_3_4_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix10460 = some suffix10461 := by decide +kernel

private theorem ok_root_3_4_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix10461 = some suffix10462 := by decide +kernel

private theorem ok_root_3_4_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix10462 = some suffix10463 := by decide +kernel

private theorem ok_root_3_4_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix10463 = some suffix10464 := by decide +kernel

private theorem ok_root_3_4_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix10464 = some suffix10481 := by decide +kernel

private theorem ok_root_3_4_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix10481 = some suffix10482 := by decide +kernel

private theorem ok_root_3_4_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix10482 = some suffix10501 := by decide +kernel

private theorem ok_root_3_4_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix10501 = some suffix10502 := by decide +kernel

private theorem ok_root_3_4_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix10502 = some suffix10535 := by decide +kernel

private theorem ok_root_3_4_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix10535 = some suffix10536 := by decide +kernel

private theorem ok_root_3_4_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix10536 = some suffix10566 := by decide +kernel

private theorem ok_root_3_4_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix10566 = some suffix10567 := by decide +kernel

private theorem ok_root_3_4_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix10567 = some suffix10600 := by decide +kernel

private theorem ok_root_3_4_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix10600 = some suffix10601 := by decide +kernel

private theorem ok_root_3_4_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix10601 = some suffix10634 := by decide +kernel

private theorem ok_root_3_4_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix10634 = some suffix10667 := by decide +kernel

private theorem ok_root_3_4_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix10667 = some suffix10668 := by decide +kernel

private theorem ok_root_3_4_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix10668 = some suffix10669 := by decide +kernel

private theorem ok_root_3_4_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix10669 = some suffix10670 := by decide +kernel

private theorem ok_root_3_4_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix10670 = some suffix10671 := by decide +kernel

private theorem ok_root_3_4_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix10671 = some suffix10697 := by decide +kernel

private theorem ok_root_3_4_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix10697 = some suffix10698 := by decide +kernel

private theorem ok_root_3_4_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix10698 = some suffix10725 := by decide +kernel

private theorem ok_root_3_4_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix10725 = some suffix10726 := by decide +kernel

private theorem ok_root_3_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.l T4_4.l T5_3.l suffix10295 = some suffix10726 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.l T4_4.l T5_3.l suffix10296 = some suffix10726
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10502)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10329)
            · exact ok_root_3_4_3_b8_b0
            · exact ok_root_3_4_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10359)
            · exact ok_root_3_4_3_b8_b2
            · exact ok_root_3_4_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10394)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10393)
            · exact ok_root_3_4_3_b8_b4
            · exact ok_root_3_4_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10427)
            · exact ok_root_3_4_3_b8_b6
            · exact ok_root_3_4_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10461)
            · exact ok_root_3_4_3_b8_b8
            · exact ok_root_3_4_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10463)
            · exact ok_root_3_4_3_b8_b10
            · exact ok_root_3_4_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10481)
            · exact ok_root_3_4_3_b8_b12
            · exact ok_root_3_4_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
            · exact ok_root_3_4_3_b8_b14
            · exact ok_root_3_4_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10667)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10535)
            · exact ok_root_3_4_3_b8_b16
            · exact ok_root_3_4_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10566)
            · exact ok_root_3_4_3_b8_b18
            · exact ok_root_3_4_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10600)
            · exact ok_root_3_4_3_b8_b20
            · exact ok_root_3_4_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
            · exact ok_root_3_4_3_b8_b22
            · exact ok_root_3_4_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10668)
            · exact ok_root_3_4_3_b8_b24
            · exact ok_root_3_4_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10670)
            · exact ok_root_3_4_3_b8_b26
            · exact ok_root_3_4_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
            · exact ok_root_3_4_3_b8_b28
            · exact ok_root_3_4_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
            · exact ok_root_3_4_3_b8_b30
            · exact ok_root_3_4_3_b8_b31

private theorem ok_root_3_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.l T4_4.l T5_3.r suffix10726 = some suffix10745 := by decide +kernel

private theorem ok_root_3_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.l T4_4.r T5_3.l suffix10745 = some suffix10850 := by decide +kernel

private theorem ok_root_3_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.l T4_4.r T5_3.r suffix10850 = some suffix10866 := by decide +kernel

private theorem ok_root_3_4_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.l T5_3.l.l suffix10867 = some suffix10900 := by decide +kernel

private theorem ok_root_3_4_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.l T5_3.l.r suffix10900 = some suffix10901 := by decide +kernel

private theorem ok_root_3_4_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.r T5_3.l.l suffix10901 = some suffix10934 := by decide +kernel

private theorem ok_root_3_4_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.l.r T5_3.l.r suffix10934 = some suffix10967 := by decide +kernel

private theorem ok_root_3_4_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.l T5_3.l.l suffix10967 = some suffix10978 := by decide +kernel

private theorem ok_root_3_4_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.l T5_3.l.r suffix10978 = some suffix10979 := by decide +kernel

private theorem ok_root_3_4_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.r T5_3.l.l suffix10979 = some suffix11010 := by decide +kernel

private theorem ok_root_3_4_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.l.r T5_3.l.r suffix11010 = some suffix11036 := by decide +kernel

private theorem ok_root_3_4_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.l T5_3.l.l suffix11036 = some suffix11048 := by decide +kernel

private theorem ok_root_3_4_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.l T5_3.l.r suffix11048 = some suffix11049 := by decide +kernel

private theorem ok_root_3_4_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.r T5_3.l.l suffix11049 = some suffix11074 := by decide +kernel

private theorem ok_root_3_4_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.l.r T5_3.l.r suffix11074 = some suffix11075 := by decide +kernel

private theorem ok_root_3_4_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.l T5_3.l.l suffix11075 = some suffix11076 := by decide +kernel

private theorem ok_root_3_4_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.l T5_3.l.r suffix11076 = some suffix11077 := by decide +kernel

private theorem ok_root_3_4_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.r T5_3.l.l suffix11077 = some suffix11087 := by decide +kernel

private theorem ok_root_3_4_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.l.r T5_3.l.r suffix11087 = some suffix11088 := by decide +kernel

private theorem ok_root_3_4_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.l T5_3.l.l suffix11088 = some suffix11121 := by decide +kernel

private theorem ok_root_3_4_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.l T5_3.l.r suffix11121 = some suffix11122 := by decide +kernel

private theorem ok_root_3_4_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.r T5_3.l.l suffix11122 = some suffix11155 := by decide +kernel

private theorem ok_root_3_4_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.l.r T5_3.l.r suffix11155 = some suffix11188 := by decide +kernel

private theorem ok_root_3_4_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.l T5_3.l.l suffix11188 = some suffix11210 := by decide +kernel

private theorem ok_root_3_4_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.l T5_3.l.r suffix11210 = some suffix11211 := by decide +kernel

private theorem ok_root_3_4_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.r T5_3.l.l suffix11211 = some suffix11244 := by decide +kernel

private theorem ok_root_3_4_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.l.r T5_3.l.r suffix11244 = some suffix11274 := by decide +kernel

private theorem ok_root_3_4_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.l T5_3.l.l suffix11274 = some suffix11294 := by decide +kernel

private theorem ok_root_3_4_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.l T5_3.l.r suffix11294 = some suffix11295 := by decide +kernel

private theorem ok_root_3_4_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.r T5_3.l.l suffix11295 = some suffix11328 := by decide +kernel

private theorem ok_root_3_4_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.l.r T5_3.l.r suffix11328 = some suffix11329 := by decide +kernel

private theorem ok_root_3_4_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.l T5_3.l.l suffix11329 = some suffix11335 := by decide +kernel

private theorem ok_root_3_4_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.l T5_3.l.r suffix11335 = some suffix11336 := by decide +kernel

private theorem ok_root_3_4_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.r T5_3.l.l suffix11336 = some suffix11364 := by decide +kernel

private theorem ok_root_3_4_3_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.l.r T5_3.l.r suffix11364 = some suffix11382 := by decide +kernel

private theorem ok_root_3_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.r T4_4.l T5_3.l suffix10866 = some suffix11382 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.r T4_4.l T5_3.l suffix10867 = some suffix11382
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11036)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10967)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10900)
            · exact ok_root_3_4_3_b12_b0
            · exact ok_root_3_4_3_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10934)
            · exact ok_root_3_4_3_b12_b2
            · exact ok_root_3_4_3_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10978)
            · exact ok_root_3_4_3_b12_b4
            · exact ok_root_3_4_3_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11010)
            · exact ok_root_3_4_3_b12_b6
            · exact ok_root_3_4_3_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11048)
            · exact ok_root_3_4_3_b12_b8
            · exact ok_root_3_4_3_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11074)
            · exact ok_root_3_4_3_b12_b10
            · exact ok_root_3_4_3_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11076)
            · exact ok_root_3_4_3_b12_b12
            · exact ok_root_3_4_3_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_3_4_3_b12_b14
            · exact ok_root_3_4_3_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11274)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11188)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11121)
            · exact ok_root_3_4_3_b12_b16
            · exact ok_root_3_4_3_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11155)
            · exact ok_root_3_4_3_b12_b18
            · exact ok_root_3_4_3_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
            · exact ok_root_3_4_3_b12_b20
            · exact ok_root_3_4_3_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11244)
            · exact ok_root_3_4_3_b12_b22
            · exact ok_root_3_4_3_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11294)
            · exact ok_root_3_4_3_b12_b24
            · exact ok_root_3_4_3_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11328)
            · exact ok_root_3_4_3_b12_b26
            · exact ok_root_3_4_3_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11335)
            · exact ok_root_3_4_3_b12_b28
            · exact ok_root_3_4_3_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11364)
            · exact ok_root_3_4_3_b12_b30
            · exact ok_root_3_4_3_b12_b31

private theorem ok_root_3_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.r T4_4.l T5_3.r suffix11382 = some suffix11399 := by decide +kernel

private theorem ok_root_3_4_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.r.l T5_3.l.l suffix11400 = some suffix11433 := by decide +kernel

private theorem ok_root_3_4_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.r.l T5_3.l.r suffix11433 = some suffix11466 := by decide +kernel

private theorem ok_root_3_4_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.r.r T5_3.l.l suffix11466 = some suffix11480 := by decide +kernel

private theorem ok_root_3_4_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.l T4_4.r.r T5_3.l.r suffix11480 = some suffix11506 := by decide +kernel

private theorem ok_root_3_4_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.r.l T5_3.l.l suffix11506 = some suffix11538 := by decide +kernel

private theorem ok_root_3_4_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.r.l T5_3.l.r suffix11538 = some suffix11571 := by decide +kernel

private theorem ok_root_3_4_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.r.r T5_3.l.l suffix11571 = some suffix11585 := by decide +kernel

private theorem ok_root_3_4_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_3.r.r T4_4.r.r T5_3.l.r suffix11585 = some suffix11617 := by decide +kernel

private theorem ok_root_3_4_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.r.l T5_3.l.l suffix11617 = some suffix11631 := by decide +kernel

private theorem ok_root_3_4_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.r.l T5_3.l.r suffix11631 = some suffix11632 := by decide +kernel

private theorem ok_root_3_4_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.r.r T5_3.l.l suffix11632 = some suffix11633 := by decide +kernel

private theorem ok_root_3_4_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.l T4_4.r.r T5_3.l.r suffix11633 = some suffix11634 := by decide +kernel

private theorem ok_root_3_4_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.r.l T5_3.l.l suffix11634 = some suffix11648 := by decide +kernel

private theorem ok_root_3_4_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.r.l T5_3.l.r suffix11648 = some suffix11649 := by decide +kernel

private theorem ok_root_3_4_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.r.r T5_3.l.l suffix11649 = some suffix11650 := by decide +kernel

private theorem ok_root_3_4_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_3.r.r T4_4.r.r T5_3.l.r suffix11650 = some suffix11651 := by decide +kernel

private theorem ok_root_3_4_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.r.l T5_3.l.l suffix11651 = some suffix11684 := by decide +kernel

private theorem ok_root_3_4_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.r.l T5_3.l.r suffix11684 = some suffix11717 := by decide +kernel

private theorem ok_root_3_4_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.r.r T5_3.l.l suffix11717 = some suffix11718 := by decide +kernel

private theorem ok_root_3_4_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.l T4_4.r.r T5_3.l.r suffix11718 = some suffix11748 := by decide +kernel

private theorem ok_root_3_4_3_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.r.l T5_3.l.l suffix11748 = some suffix11781 := by decide +kernel

private theorem ok_root_3_4_3_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.r.l T5_3.l.r suffix11781 = some suffix11814 := by decide +kernel

private theorem ok_root_3_4_3_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.r.r T5_3.l.l suffix11814 = some suffix11815 := by decide +kernel

private theorem ok_root_3_4_3_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_3.r.r T4_4.r.r T5_3.l.r suffix11815 = some suffix11848 := by decide +kernel

private theorem ok_root_3_4_3_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.r.l T5_3.l.l suffix11848 = some suffix11874 := by decide +kernel

private theorem ok_root_3_4_3_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.r.l T5_3.l.r suffix11874 = some suffix11904 := by decide +kernel

private theorem ok_root_3_4_3_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.r.r T5_3.l.l suffix11904 = some suffix11905 := by decide +kernel

private theorem ok_root_3_4_3_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.l T4_4.r.r T5_3.l.r suffix11905 = some suffix11906 := by decide +kernel

private theorem ok_root_3_4_3_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.r.l T5_3.l.l suffix11906 = some suffix11938 := by decide +kernel

private theorem ok_root_3_4_3_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.r.l T5_3.l.r suffix11938 = some suffix11971 := by decide +kernel

private theorem ok_root_3_4_3_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.r.r T5_3.l.l suffix11971 = some suffix11972 := by decide +kernel

private theorem ok_root_3_4_3_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_3.r.r T4_4.r.r T5_3.l.r suffix11972 = some suffix11996 := by decide +kernel

private theorem ok_root_3_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_3.r T4_4.r T5_3.l suffix11399 = some suffix11996 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.r T3_3.r T4_4.r T5_3.l suffix11400 = some suffix11996
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11651)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11617)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11433)
            · exact ok_root_3_4_3_b14_b0
            · exact ok_root_3_4_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11480)
            · exact ok_root_3_4_3_b14_b2
            · exact ok_root_3_4_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
            · exact ok_root_3_4_3_b14_b4
            · exact ok_root_3_4_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11585)
            · exact ok_root_3_4_3_b14_b6
            · exact ok_root_3_4_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11631)
            · exact ok_root_3_4_3_b14_b8
            · exact ok_root_3_4_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11633)
            · exact ok_root_3_4_3_b14_b10
            · exact ok_root_3_4_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11648)
            · exact ok_root_3_4_3_b14_b12
            · exact ok_root_3_4_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11650)
            · exact ok_root_3_4_3_b14_b14
            · exact ok_root_3_4_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11684)
            · exact ok_root_3_4_3_b14_b16
            · exact ok_root_3_4_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
            · exact ok_root_3_4_3_b14_b18
            · exact ok_root_3_4_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11781)
            · exact ok_root_3_4_3_b14_b20
            · exact ok_root_3_4_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11815)
            · exact ok_root_3_4_3_b14_b22
            · exact ok_root_3_4_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
            · exact ok_root_3_4_3_b14_b24
            · exact ok_root_3_4_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11905)
            · exact ok_root_3_4_3_b14_b26
            · exact ok_root_3_4_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11938)
            · exact ok_root_3_4_3_b14_b28
            · exact ok_root_3_4_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11972)
            · exact ok_root_3_4_3_b14_b30
            · exact ok_root_3_4_3_b14_b31

private theorem ok_root_3_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_3.r T4_4.r T5_3.r suffix11996 = some suffix12029 := by decide +kernel

private theorem ok_root_3_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.l T4_4.l T5_3.l suffix12029 = some suffix12125 := by decide +kernel

private theorem ok_root_3_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.l T4_4.l T5_3.r suffix12125 = some suffix12126 := by decide +kernel

private theorem ok_root_3_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.l T4_4.r T5_3.l suffix12126 = some suffix12145 := by decide +kernel

private theorem ok_root_3_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.l T4_4.r T5_3.r suffix12145 = some suffix12146 := by decide +kernel

private theorem ok_root_3_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.r T4_4.l T5_3.l suffix12146 = some suffix12163 := by decide +kernel

private theorem ok_root_3_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.r T4_4.l T5_3.r suffix12163 = some suffix12164 := by decide +kernel

private theorem ok_root_3_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_3.r T4_4.r T5_3.l suffix12164 = some suffix12181 := by decide +kernel

private theorem ok_root_3_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_3.r T4_4.r T5_3.r suffix12181 = some suffix12182 := by decide +kernel

private theorem ok_root_3_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.l T4_4.l T5_3.l suffix12182 = some suffix12339 := by decide +kernel

private theorem ok_root_3_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.l T4_4.l T5_3.r suffix12339 = some suffix12340 := by decide +kernel

private theorem ok_root_3_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.l T4_4.r T5_3.l suffix12340 = some suffix12356 := by decide +kernel

private theorem ok_root_3_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.l T4_4.r T5_3.r suffix12356 = some suffix12357 := by decide +kernel

private theorem ok_root_3_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.r T4_4.l T5_3.l suffix12357 = some suffix12550 := by decide +kernel

private theorem ok_root_3_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.r T4_4.l T5_3.r suffix12550 = some suffix12551 := by decide +kernel

private theorem ok_root_3_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_3.r T4_4.r T5_3.l suffix12551 = some suffix12611 := by decide +kernel

private theorem ok_root_3_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_3.r T4_4.r T5_3.r suffix12611 = some suffix12612 := by decide +kernel

private theorem ok_root_3_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_4.v).add T5_3.v) T1_7 T2_0 T3_3 T4_4 T5_3 suffix7624 = some suffix12612 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_3 T4_4 T5_3 suffix7625 = some suffix12612
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12029)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10295)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
            · exact ok_root_3_4_3_b0
            · exact ok_root_3_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9001)
            · exact ok_root_3_4_3_b2
            · exact ok_root_3_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
            · exact ok_root_3_4_3_b4
            · exact ok_root_3_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10159)
            · exact ok_root_3_4_3_b6
            · exact ok_root_3_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
            · exact ok_root_3_4_3_b8
            · exact ok_root_3_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10850)
            · exact ok_root_3_4_3_b10
            · exact ok_root_3_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11382)
            · exact ok_root_3_4_3_b12
            · exact ok_root_3_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11996)
            · exact ok_root_3_4_3_b14
            · exact ok_root_3_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12182)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12125)
            · exact ok_root_3_4_3_b16
            · exact ok_root_3_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12145)
            · exact ok_root_3_4_3_b18
            · exact ok_root_3_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12163)
            · exact ok_root_3_4_3_b20
            · exact ok_root_3_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12181)
            · exact ok_root_3_4_3_b22
            · exact ok_root_3_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12339)
            · exact ok_root_3_4_3_b24
            · exact ok_root_3_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12356)
            · exact ok_root_3_4_3_b26
            · exact ok_root_3_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12550)
            · exact ok_root_3_4_3_b28
            · exact ok_root_3_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12611)
            · exact ok_root_3_4_3_b30
            · exact ok_root_3_4_3_b31

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix12612 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix12625 = some suffix12625 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix5333 = some suffix12625 := by
  have h12 : allH [] run_root_3_4 suffix12625 = some suffix12625 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

private theorem ok_root_3_5 : run_root_3 T4_5 suffix12625 = some suffix12711 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix12711 = some suffix12713 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix12713 = some suffix12713 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix12713 = some suffix12713 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12713 = some suffix12715 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12715 = some suffix12715 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12715 = some suffix12715 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2907 = some suffix12715 := by
  have h12 : allH [] run_root_3 suffix12715 = some suffix12715 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12715 = some suffix12928 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12928 = some suffix12934 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12934 = some suffix12948 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12948 = some suffix12973 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12973 = some suffix12985 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12985 = some suffix12990 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12990 = some suffix12996 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12996 = some suffix13007 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_0.v) T1_7 T2_0 L3 L4 L5 suffix0 = some suffix13007 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_0 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_00

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_0 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_0 L3 L4 L5 hs_7_0 = true := by
  rw [Replay07_00.original]
  exact Replay07_00.checked
#print axioms sub2_7_0
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_0 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
